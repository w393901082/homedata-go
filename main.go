package main

import (
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"
)

// 默认配置
const (
	meterHost     = "192.168.123.16:8899"
	meterSlaveID  = byte(1)
	sensorSlaveID = byte(2)
	webPort       = 13931
	cacheTTL      = 2 * time.Second
	readTimeout   = 3 * time.Second

	// 三档阶梯电价标准（按自然年累计用电量计算）
	tier1Limit = 2160.0
	tier2Limit = 3120.0
	tier1Price = 0.56
	tier2Price = 0.61
	tier3Price = 0.86
)

var (
	cstZone  = time.FixedZone("CST", 8*3600)
	baseDir  string
	jsonPath string

	stateLock sync.Mutex
	cacheData *DashboardData
	cacheTS   time.Time
)

type HardwareData struct {
	TotalKwh *float64
	Voltage  *float64
	Power    *float64
	Temp     *float64
	Humi     *float64
}

type Record struct {
	Date       string  `json:"date"`
	StartTotal float64 `json:"start_total"`
	EndTotal   float64 `json:"end_total"`
	DailyKwh   float64 `json:"daily_kwh"`
}

type Store struct {
	BaseKwh *float64 `json:"base_kwh"`
	Records []Record `json:"records"`
}

type Stats struct {
	TotalKwh     float64
	YearKwh      float64
	MonthKwh     float64
	TodayKwh     float64
	TotalCost    float64
	YearCost     float64
	MonthCost    float64
	TodayCost    float64
	CurrentPrice float64
	DailyCosts   map[string]float64
}

type DashboardData struct {
	OK            bool               `json:"ok"`
	ElectricPrice float64            `json:"electric_price"`
	TotalKwh      float64            `json:"total_kwh"`
	YearKwh       float64            `json:"year_kwh"`
	MonthKwh      float64            `json:"month_kwh"`
	TodayKwh      float64            `json:"today_kwh"`
	TotalCost     float64            `json:"total_cost"`
	YearCost      float64            `json:"year_cost"`
	MonthCost     float64            `json:"month_cost"`
	TodayCost     float64            `json:"today_cost"`
	DailyCosts    map[string]float64 `json:"daily_costs"`
	Temp          *float64           `json:"temp"`
	Humi          *float64           `json:"humi"`
	Voltage       *float64           `json:"voltage"`
	Power         *float64           `json:"power"`
}

func nowCST() time.Time {
	return time.Now().In(cstZone)
}

func logMsg(format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	fmt.Printf("[%s] %s\n", nowCST().Format("15:04:05"), msg)
}

func roundTo(val float64, decimals int) float64 {
	pow := math.Pow(10, float64(decimals))
	return math.Round(val*pow) / pow
}

func floatPtr(v float64) *float64 {
	return &v
}

func calcTieredCost(annualKwh float64) float64 {
	kwh := math.Max(0.0, annualKwh)
	var cost float64
	if kwh <= tier1Limit {
		cost = kwh * tier1Price
	} else if kwh <= tier2Limit {
		cost = tier1Limit*tier1Price + (kwh-tier1Limit)*tier2Price
	} else {
		cost = tier1Limit*tier1Price + (tier2Limit-tier1Limit)*tier2Price + (kwh-tier2Limit)*tier3Price
	}
	return roundTo(cost, 2)
}

func getCurrentTierPrice(annualKwh float64) float64 {
	if annualKwh <= tier1Limit {
		return tier1Price
	}
	if annualKwh <= tier2Limit {
		return tier2Price
	}
	return tier3Price
}

func calcCRC(data []byte) uint16 {
	var crc uint16 = 0xFFFF
	for _, b := range data {
		crc ^= uint16(b)
		for i := 0; i < 8; i++ {
			if crc&1 != 0 {
				crc = (crc >> 1) ^ 0xA001
			} else {
				crc >>= 1
			}
		}
	}
	return crc
}

func clearSocketBuffer(conn net.Conn) {
	_ = conn.SetReadDeadline(time.Now().Add(10 * time.Millisecond))
	buf := make([]byte, 1024)
	for {
		n, err := conn.Read(buf)
		if n == 0 || err != nil {
			break
		}
	}
	_ = conn.SetReadDeadline(time.Now().Add(readTimeout))
}

func makeModbusRequest(slaveID, function byte, start, count uint16) []byte {
	frame := []byte{
		slaveID,
		function,
		byte(start >> 8),
		byte(start & 0xFF),
		byte(count >> 8),
		byte(count & 0xFF),
	}
	crc := calcCRC(frame)
	frame = append(frame, byte(crc&0xFF), byte(crc>>8))
	return frame
}

func readModbusResponse(conn net.Conn, slaveID, expectedFunc, expectedBytes byte) ([]byte, error) {
	_ = conn.SetReadDeadline(time.Now().Add(readTimeout))
	header := make([]byte, 3)
	if _, err := io.ReadFull(conn, header); err != nil {
		return nil, err
	}

	respID, fn, byteCount := header[0], header[1], header[2]
	if respID != slaveID {
		return nil, fmt.Errorf("从站地址不匹配: 收到 %d，预期 %d", respID, slaveID)
	}
	if fn == (expectedFunc | 0x80) {
		crcBuf := make([]byte, 2)
		_, _ = io.ReadFull(conn, crcBuf)
		return nil, fmt.Errorf("Modbus 异常响应: 0x%02X", byteCount)
	}
	if fn != expectedFunc {
		return nil, fmt.Errorf("功能码不匹配: 0x%02X", fn)
	}
	if byteCount != expectedBytes {
		return nil, fmt.Errorf("响应字节数错误: 收到 %d，预期 %d", byteCount, expectedBytes)
	}

	tail := make([]byte, int(byteCount)+2)
	if _, err := io.ReadFull(conn, tail); err != nil {
		return nil, err
	}

	frame := append(header, tail...)
	receivedCRC := uint16(frame[len(frame)-2]) | (uint16(frame[len(frame)-1]) << 8)
	if receivedCRC != calcCRC(frame[:len(frame)-2]) {
		return nil, errors.New("Modbus CRC 校验失败")
	}
	return frame, nil
}

func readMeter(conn net.Conn) (totalKwh, voltage, power float64, err error) {
	clearSocketBuffer(conn)
	_ = conn.SetWriteDeadline(time.Now().Add(readTimeout))
	if _, err = conn.Write(makeModbusRequest(meterSlaveID, 0x04, 0x012C, 14)); err != nil {
		return
	}
	resp, err := readModbusResponse(conn, meterSlaveID, 0x04, 28)
	if err != nil {
		return
	}

	values := make([]float64, 7)
	for i := 0; i < 7; i++ {
		bits := binary.BigEndian.Uint32(resp[3+i*4 : 7+i*4])
		v := float64(math.Float32frombits(bits))
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return 0, 0, 0, errors.New("电表返回非法浮点数")
		}
		values[i] = v
	}

	return roundTo(values[5], 2), roundTo(values[0], 1), roundTo(values[2], 0), nil
}

func readTempHumi(conn net.Conn) (temp, humi float64, err error) {
	clearSocketBuffer(conn)
	_ = conn.SetWriteDeadline(time.Now().Add(readTimeout))
	if _, err = conn.Write(makeModbusRequest(sensorSlaveID, 0x04, 0, 2)); err != nil {
		return
	}
	resp, err := readModbusResponse(conn, sensorSlaveID, 0x04, 4)
	if err != nil {
		return
	}

	rawTemp := binary.BigEndian.Uint16(resp[3:5])
	rawHumi := binary.BigEndian.Uint16(resp[5:7])
	if rawTemp < 10000 {
		temp = float64(rawTemp) * 0.1
	} else {
		temp = -float64(rawTemp-10000) * 0.1
	}
	humi = float64(rawHumi) * 0.1
	return roundTo(temp, 1), roundTo(humi, 1), nil
}

func parseMeterAddr() string {
	if strings.Contains(meterHost, ":") {
		return meterHost
	}
	return meterHost + ":8899"
}

func collectHardware(needSensor bool) HardwareData {
	var res HardwareData
	addr := parseMeterAddr()

	conn, err := net.DialTimeout("tcp", addr, readTimeout)
	if err != nil {
		logMsg("网关连接失败 (%s): %v", meterHost, err)
		return res
	}
	defer conn.Close()

	time.Sleep(200 * time.Millisecond)

	for attempt := 0; attempt < 2; attempt++ {
		kwh, v, p, err := readMeter(conn)
		if err == nil {
			res.TotalKwh = floatPtr(kwh)
			res.Voltage = floatPtr(v)
			res.Power = floatPtr(p)
			break
		}
		if attempt == 0 {
			time.Sleep(200 * time.Millisecond)
		} else {
			logMsg("电表读取失败: %v", err)
		}
	}

	if needSensor {
		time.Sleep(100 * time.Millisecond)
		t, h, err := readTempHumi(conn)
		if err == nil {
			res.Temp = floatPtr(t)
			res.Humi = floatPtr(h)
		} else {
			logMsg("温湿度读取失败: %v", err)
		}
	}

	return res
}

func loadStore() (Store, error) {
	data, err := os.ReadFile(jsonPath)
	if err != nil {
		if os.IsNotExist(err) {
			return Store{Records: []Record{}}, nil
		}
		return Store{}, err
	}
	var s Store
	if err := json.Unmarshal(data, &s); err != nil {
		return Store{}, err
	}
	if s.Records == nil {
		s.Records = []Record{}
	}
	return s, nil
}

func writeStore(s Store) error {
	if err := os.MkdirAll(filepath.Dir(jsonPath), 0755); err != nil {
		return err
	}
	raw, err := json.MarshalIndent(s, "", "  ")
	if err != nil {
		return err
	}
	tmpPath := jsonPath + ".tmp"
	f, err := os.OpenFile(tmpPath, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0644)
	if err != nil {
		return err
	}
	if _, err := f.Write(raw); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Sync(); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	return os.Rename(tmpPath, jsonPath)
}

func syncAndReadStats(currentMeterKwh *float64, writeDisk bool) Stats {
	now := nowCST()
	today := now.Format("2006-01-02")
	monthPrefix := now.Format("2006-01")
	yearPrefix := now.Format("2006")

	store, err := loadStore()
	if err != nil {
		logMsg("JSON 读取失败 (%s): %v", jsonPath, err)
		store = Store{Records: []Record{}}
	}

	if currentMeterKwh != nil {
		cur := *currentMeterKwh
		if store.BaseKwh == nil {
			store.BaseKwh = floatPtr(roundTo(cur, 2))
		}

		n := len(store.Records)
		if n > 0 && store.Records[n-1].Date == today {
			startTotal := store.Records[n-1].StartTotal
			dailyKwh := math.Max(0.0, cur-startTotal)
			store.Records[n-1].EndTotal = roundTo(cur, 2)
			store.Records[n-1].DailyKwh = roundTo(dailyKwh, 2)
		} else {
			var startTotal float64
			if n > 0 {
				startTotal = store.Records[n-1].EndTotal
			} else {
				startTotal = *store.BaseKwh
			}
			dailyKwh := math.Max(0.0, cur-startTotal)
			store.Records = append(store.Records, Record{
				Date:       today,
				StartTotal: roundTo(startTotal, 2),
				EndTotal:   roundTo(cur, 2),
				DailyKwh:   roundTo(dailyKwh, 2),
			})
		}

		if writeDisk {
			if err := writeStore(store); err != nil {
				logMsg("JSON 写入失败 (%s): %v", jsonPath, err)
			}
		}
	}

	yearlyKwhMap := make(map[string]float64)
	dailyCosts := make(map[string]float64)
	var todayKwh, monthKwh, runningYearKwh float64

	for _, item := range store.Records {
		if len(item.Date) < 10 {
			continue
		}
		yr := item.Date[:4]
		yearlyKwhMap[yr] += item.DailyKwh

		if yr == yearPrefix {
			prevYearKwh := runningYearKwh
			runningYearKwh += item.DailyKwh
			if strings.HasPrefix(item.Date, monthPrefix) {
				monthKwh += item.DailyKwh
				if dayNum, err := strconv.Atoi(item.Date[8:10]); err == nil {
					dayKey := strconv.Itoa(dayNum)
					dayCost := roundTo(
						math.Max(0.0, calcTieredCost(runningYearKwh)-calcTieredCost(prevYearKwh)),
						2,
					)
					dailyCosts[dayKey] = dayCost
				}
			}
		}

		if item.Date == today {
			todayKwh = item.DailyKwh
		}
	}

	yearKwh := roundTo(yearlyKwhMap[yearPrefix], 2)
	monthKwh = roundTo(monthKwh, 2)
	todayKwh = roundTo(todayKwh, 2)

	var totalUsedKwh float64
	for _, v := range yearlyKwhMap {
		totalUsedKwh += v
	}
	totalUsedKwh = roundTo(totalUsedKwh, 2)

	yearCost := calcTieredCost(yearKwh)
	beforeTodayYearKwh := math.Max(0.0, yearKwh-todayKwh)
	todayCost := roundTo(math.Max(0.0, yearCost-calcTieredCost(beforeTodayYearKwh)), 2)

	beforeMonthYearKwh := math.Max(0.0, yearKwh-monthKwh)
	monthCost := roundTo(math.Max(0.0, yearCost-calcTieredCost(beforeMonthYearKwh)), 2)

	var pastYearsCost float64
	for yr, kwh := range yearlyKwhMap {
		if yr != yearPrefix {
			pastYearsCost += calcTieredCost(kwh)
		}
	}
	totalCost := roundTo(pastYearsCost+yearCost, 2)

	return Stats{
		TotalKwh:     totalUsedKwh,
		YearKwh:      yearKwh,
		MonthKwh:     monthKwh,
		TodayKwh:     todayKwh,
		TotalCost:    totalCost,
		YearCost:     yearCost,
		MonthCost:    monthCost,
		TodayCost:    todayCost,
		CurrentPrice: getCurrentTierPrice(yearKwh),
		DailyCosts:   dailyCosts,
	}
}

func getDashboardData(force bool) DashboardData {
	stateLock.Lock()
	defer stateLock.Unlock()

	if !force && cacheData != nil && time.Since(cacheTS) < cacheTTL {
		return *cacheData
	}

	hw := collectHardware(true)
	stats := syncAndReadStats(hw.TotalKwh, false)
	ok := hw.TotalKwh != nil || hw.Temp != nil

	result := DashboardData{
		OK:            ok,
		ElectricPrice: stats.CurrentPrice,
		TotalKwh:      stats.TotalKwh,
		YearKwh:       stats.YearKwh,
		MonthKwh:      stats.MonthKwh,
		TodayKwh:      stats.TodayKwh,
		TotalCost:     stats.TotalCost,
		YearCost:      stats.YearCost,
		MonthCost:     stats.MonthCost,
		TodayCost:     stats.TodayCost,
		DailyCosts:    stats.DailyCosts,
		Temp:          hw.Temp,
		Humi:          hw.Humi,
		Voltage:       hw.Voltage,
		Power:         hw.Power,
	}

	if ok {
		copied := result
		cacheData = &copied
		cacheTS = time.Now()
	}

	return result
}

func backgroundRecorder() {
	lastSlot := ""
	for {
		now := nowCST()
		slot := now.Format("2006-01-02 15:04")
		endOfDay := now.Hour() == 23 && now.Minute() == 59

		if (now.Minute() == 0 || endOfDay) && slot != lastSlot {
			targetDate := now.Format("2006-01-02")
			retryDelay := 10 * time.Second
			if endOfDay {
				retryDelay = 2 * time.Second
			}

			for i := 0; i < 5; i++ {
				if endOfDay && nowCST().Format("2006-01-02") != targetDate {
					logMsg("23:59 归档重试已跨天，放弃本次归档")
					break
				}

				done := false
				stateLock.Lock()
				hw := collectHardware(false)
				if hw.TotalKwh != nil {
					if endOfDay && nowCST().Format("2006-01-02") != targetDate {
						logMsg("23:59 采集完成时已跨天，放弃写入")
						done = true
					} else {
						syncAndReadStats(hw.TotalKwh, true)
						lastSlot = slot
						logMsg("自动归档成功: %.2f kWh", *hw.TotalKwh)
						done = true
					}
				}
				stateLock.Unlock()

				if done {
					break
				}
				time.Sleep(retryDelay)
			}
		}

		time.Sleep(20 * time.Second)
	}
}

const htmlPage = `<!doctype html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no">
<meta name="theme-color" id="theme-color" content="#1677ff">
<title>家庭数据看板</title>
<style>
*{box-sizing:border-box}html,body{height:100%;margin:0;overflow:hidden}
body{display:flex;justify-content:center;background:#f5f6f8;color:#1f2329;
font-family:-apple-system,BlinkMacSystemFont,"PingFang SC","Helvetica Neue",Arial,sans-serif}
#app{width:100%;max-width:430px;height:100dvh;padding-bottom:18px;display:flex;flex-direction:column;overflow:hidden}
#ptr{height:0;flex:none;overflow:hidden;background:#1677ff;color:white;display:grid;place-items:center;font-size:13px;transition:background .4s ease}
header{flex:none;padding:38px 20px 60px;text-align:center;color:white;
background:linear-gradient(180deg,#1677ff,#2b85ff);border-radius:0 0 32px 32px;transition:background .4s ease}
#label{font-size:13px;color:rgba(255,255,255,.85);cursor:pointer;user-select:none}
#total{font-size:42px;font-weight:700;line-height:1.2;margin:6px 0 24px;font-variant-numeric:tabular-nums;cursor:pointer;user-select:none;display:inline-block;transition:transform .35s cubic-bezier(.4,0,.2,1),opacity .2s}
.stats{display:flex}.stat{flex:1}.value{font-size:20px;font-weight:600;font-variant-numeric:tabular-nums;display:inline-block;transition:transform .35s cubic-bezier(.4,0,.2,1),opacity .2s}
.flipping{transform:perspective(600px) rotateX(90deg);opacity:.3}
.caption{font-size:12px;color:rgba(255,255,255,.85);margin-top:4px}
.env{flex:none;position:relative;z-index:1;margin:-30px 16px 16px;padding:18px 8px;background:white;border-radius:12px;box-shadow:0 4px 16px #1677ff14}
.row{display:grid;grid-template-columns:1fr 1fr 1fr;align-items:center;text-align:center}
.metric{font-size:20px;font-weight:600;font-variant-numeric:tabular-nums;white-space:nowrap}
.unit{font-size:13px;color:#687080;font-weight:400;margin-left:2px}
.center{font-size:13px;color:#8c939d;white-space:nowrap}
main{flex:1;min-height:0;margin:0 16px;padding:22px 10px 16px;background:white;border-radius:14px;display:flex;flex-direction:column}
.calendar{flex:1;min-height:0;margin:30px 8px 14px;display:flex;flex-direction:column}
.week,.days{display:grid;grid-template-columns:repeat(7,1fr);justify-items:center}
.week{padding-bottom:8px;border-bottom:1px solid #f0f1f5;color:#8c939d;font-size:12px}
.days{flex:1;align-content:space-between;grid-auto-rows:38px;position:relative;padding-top:10px}
.day{width:38px;height:38px;display:flex;flex-direction:column;align-items:center;justify-content:center;font-size:14px;font-weight:600;line-height:1.1;border-radius:8px;z-index:1}
.day-cost{font-size:10px;font-weight:400;color:#8c939d;margin-top:2px;line-height:1;font-variant-numeric:tabular-nums}
.day.past{color:#c9cdd4}.day.past .day-cost{color:#b0b5bd}
.day.today{border:1px solid #1677ff;color:#1677ff;background:#1677ff0a}.day.today .day-cost{color:#1677ff}
.poem{flex:none;border-top:1px dashed #ebedf0;padding:14px 8px 0;text-align:center;color:#4e5969;font-size:14px;line-height:1.6}
@media(max-height:700px){header{padding-top:22px;padding-bottom:48px}#total{margin-bottom:16px}.calendar{margin-top:20px}}
</style>
</head>
<body>
<div id="app">
<div id="ptr">下拉刷新</div>
<header id="header">
<div id="label" onclick="toggleMode()">累计电费(元)</div>
<div><span id="total" onclick="toggleMode()">--</span></div>
<div class="stats">
<div class="stat"><div class="value" id="year">--</div><div class="caption">今年</div></div>
<div class="stat"><div class="value" id="month">--</div><div class="caption">本月</div></div>
<div class="stat"><div class="value" id="today">--</div><div class="caption">今天</div></div>
</div>
</header>
<div class="env"><div class="row">
<div class="metric"><span id="temp">--</span><span class="unit">°C</span></div>
<div class="center">温度 | 湿度</div>
<div class="metric"><span id="humi">--</span><span class="unit">%</span></div>
</div></div>
<main>
<div class="row">
<div class="metric"><span id="voltage">--</span><span class="unit">V</span></div>
<div class="center">电压 | 负载</div>
<div class="metric"><span id="power">--</span><span class="unit">W</span></div>
</div>
<div class="calendar">
<div class="week"><span>一</span><span>二</span><span>三</span><span>四</span><span>五</span><span>六</span><span>日</span></div>
<div class="days" id="days"></div>
</div>
<div class="poem">
    <span id="jinrishici-sentence">正在加载今日诗词....</span>
</div>
</main>
</div>
<script src="https://sdk.jinrishici.com/v2/browser/jinrishici.js" charset="utf-8" async></script>
<script>
let mode="cost",latest=null,animating=false,revertTimer=null;
const $=id=>document.getElementById(id);
function fmt(id,value,digits=2){
  $(id).textContent=value===null||value===undefined||!Number.isFinite(Number(value))
    ?"--":Number(value).toFixed(digits);
}
function applyTierTheme(price){
  const p=Number(price)||0.56;
  let top="#1677ff",bottom="#2b85ff";
  if(p>=0.80){
    top="#cf1322";bottom="#f5222d";
  }else if(p>=0.60){
    top="#d46b08";bottom="#fa8c16";
  }
  $("header").style.background="linear-gradient(180deg,"+top+","+bottom+")";
  $("ptr").style.background=top;
  const meta=$("theme-color");
  if(meta)meta.setAttribute("content",top);
}
function renderHeader(){
  if(!latest)return;
  const kwh=mode==="kwh";
  $("label").textContent=kwh?"累计电量(度)":"累计电费(元)";
  for(const [id,kwhKey,costKey] of [
    ["total","total_kwh","total_cost"],
    ["year","year_kwh","year_cost"],
    ["month","month_kwh","month_cost"],
    ["today","today_kwh","today_cost"]
  ]){
    fmt(id,kwh?latest[kwhKey]:latest[costKey]);
  }
}
function switchModeWithFlip(targetMode){
  if(!latest||animating||mode===targetMode)return;
  animating=true;
  const els=[$("total"),$("year"),$("month"),$("today")];
  els.forEach(el=>el.classList.add("flipping"));
  setTimeout(()=>{
    mode=targetMode;
    renderHeader();
    els.forEach(el=>el.classList.remove("flipping"));
    setTimeout(()=>{animating=false},180);
  },160);
}
function render(d){
  latest=d;
  applyTierTheme(d.electric_price);
  renderHeader();
  renderCalendar();
  fmt("temp",d.temp,1);fmt("humi",d.humi,1);fmt("voltage",d.voltage,1);fmt("power",d.power,0);
}
function renderCalendar(){
  const now=new Date(),year=now.getFullYear(),month=now.getMonth(),today=now.getDate();
  const offset=(new Date(year,month,1).getDay()+6)%7;
  const count=new Date(year,month+1,0).getDate(),total=Math.ceil((offset+count)/7)*7;
  const costs=(latest&&latest.daily_costs)||{};
  $("days").innerHTML="";
  for(let i=0;i<total;i++){
    const day=i-offset+1,el=document.createElement("div");
    el.className="day";
    if(day>0&&day<=count){
      const num=document.createElement("span");
      num.textContent=day;
      el.appendChild(num);
      if(costs[day]!==undefined){
        const costEl=document.createElement("span");
        costEl.className="day-cost";
        costEl.textContent=Number(costs[day]).toFixed(2);
        el.appendChild(costEl);
      }
      if(day<today)el.classList.add("past");
      if(day===today)el.classList.add("today");
    }
    $("days").appendChild(el);
  }
}
async function load(force=false){
  try{
    const r=await fetch("/api/data?t="+Date.now()+(force?"&force=1":""));
    if(!r.ok)return false;
    const d=await r.json();
    if(!d.ok)return false;
    render(d);return true;
  }catch(e){return false}
}
function toggleMode(){
  if(!latest||animating)return;
  if(revertTimer){clearTimeout(revertTimer);revertTimer=null;}
  const nextMode=mode==="cost"?"kwh":"cost";
  switchModeWithFlip(nextMode);
  if(nextMode==="kwh"){
    revertTimer=setTimeout(()=>{
      revertTimer=null;
      switchModeWithFlip("cost");
    },5000);
  }
}
let startY=0,pulling=false;
document.addEventListener("touchstart",e=>{startY=e.touches[0].clientY;pulling=true},{passive:true});
document.addEventListener("touchmove",e=>{
  if(!pulling)return;
  const distance=e.touches[0].clientY-startY;
  if(distance>0){e.preventDefault();const height=Math.min(distance*.45,72);
    $("ptr").style.height=height+"px";$("ptr").textContent=height>=45?"释放立即刷新":"下拉刷新"}
},{passive:false});
document.addEventListener("touchend",async()=>{
  if(!pulling)return;pulling=false;
  if(parseFloat($("ptr").style.height||"0")>=45){
    $("ptr").style.height="42px";$("ptr").textContent="正在采集数据...";
    renderCalendar();const ok=await load(true);$("ptr").textContent=ok?"刷新成功":"采集失败";
    setTimeout(()=>{$("ptr").style.height="0px"},600);
  }else $("ptr").style.height="0px";
});
renderCalendar();load();
</script>
</body>
</html>`

func main() {
	exe, err := os.Executable()
	if err != nil {
		baseDir = "."
	} else {
		baseDir = filepath.Dir(exe)
	}
	jsonPath = filepath.Join(baseDir, "data.json")

	logMsg("启动目录: %s", baseDir)
	logMsg("数据文件: %s", jsonPath)
	logMsg("网关: %s", meterHost)
	logMsg("访问端口: %d", webPort)

	go backgroundRecorder()

	mux := http.NewServeMux()
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/" && r.URL.Path != "/index.html" {
			http.NotFound(w, r)
			return
		}
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		_, _ = w.Write([]byte(htmlPage))
	})

	mux.HandleFunc("/api/data", func(w http.ResponseWriter, r *http.Request) {
		force := r.URL.Query().Get("force") == "1"
		payload := getDashboardData(force)
		body, err := json.Marshal(payload)
		if err != nil {
			http.Error(w, "json encode error", http.StatusInternalServerError)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_, _ = w.Write(body)
	})

	addr := fmt.Sprintf("0.0.0.0:%d", webPort)
	if err := http.ListenAndServe(addr, mux); err != nil {
		logMsg("服务异常退出: %v", err)
	}
}
