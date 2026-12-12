package main

import (
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"net"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"syscall"
	"time"
)

// 默认配置
const (
	meterHost     = "192.168.123.16:8899"
	meterSlaveID  = 1
	sensorSlaveID = 2
	webPort       = 13931
	cacheTTL      = 2 * time.Second
	readTimeout   = 3 * time.Second

	// 阶梯电价标准（区分供暖期与非供暖期）
	tier1Price = 0.56
	tier2Price = 0.61
	tier3Price = 0.86

	// 非供暖期：3月16日 - 11月14日（三档）
	nonHeatingT1 = 1440.0
	nonHeatingT2 = 2080.0

	// 供暖期：11月15日 - 次年3月15日（两档）
	heatingT1 = 1120.0
)

var (
	cstZone   = time.FixedZone("CST", 8*3600)
	baseDir   string
	jsonPath  string
	stateLock sync.Mutex
	cacheData *DashboardData
	cacheTS   time.Time
)

type HardwareResult struct {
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

type StatsResult struct {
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
	Temp          *float64           `json:"temp"`
	Humi          *float64           `json:"humi"`
	Voltage       *float64           `json:"voltage"`
	Power         *float64           `json:"power"`
	DailyCosts    map[string]float64 `json:"daily_costs"`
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

// getBillingPeriod 根据日期返回 (周期类型, 唯一周期ID)
func getBillingPeriod(dateStr string) (string, string) {
	var y, m, d int
	_, _ = fmt.Sscanf(dateStr[:10], "%d-%d-%d", &y, &m, &d)

	isNonHeating := (m > 3 || (m == 3 && d >= 16)) && (m < 11 || (m == 11 && d <= 14))
	if isNonHeating {
		return "non_heating", fmt.Sprintf("%d-non_heating", y)
	}

	startYear := y
	if m < 11 || (m == 11 && d < 15) {
		startYear = y - 1
	}
	return "heating", fmt.Sprintf("%d-heating", startYear)
}

// calcPeriodCost 计算当前周期累计电费（保留精度，最后汇总时再四舍五入）
func calcPeriodCost(periodType string, periodKwh float64) float64 {
	kwh := math.Max(0.0, periodKwh)
	if periodType == "heating" {
		if kwh <= heatingT1 {
			return kwh * tier1Price
		}
		return heatingT1*tier1Price + (kwh-heatingT1)*tier2Price
	}

	if kwh <= nonHeatingT1 {
		return kwh * tier1Price
	}
	if kwh <= nonHeatingT2 {
		return nonHeatingT1*tier1Price + (kwh-nonHeatingT1)*tier2Price
	}
	return nonHeatingT1*tier1Price +
		(nonHeatingT2-nonHeatingT1)*tier2Price +
		(kwh-nonHeatingT2)*tier3Price
}

// getCurrentTierPrice 获取当前周期累计电量所处的实时单价
func getCurrentTierPrice(periodType string, periodKwh float64) float64 {
	if periodType == "heating" {
		if periodKwh <= heatingT1 {
			return tier1Price
		}
		return tier2Price
	}
	if periodKwh <= nonHeatingT1 {
		return tier1Price
	}
	if periodKwh <= nonHeatingT2 {
		return tier2Price
	}
	return tier3Price
}

func calcCRC(data []byte) uint16 {
	var crc uint16 = 0xFFFF
	for _, b := range data {
		crc ^= uint16(b)
		for i := 0; i < 8; i++ {
			if (crc & 1) != 0 {
				crc = (crc >> 1) ^ 0xA001
			} else {
				crc >>= 1
			}
		}
	}
	return crc
}

func sendAll(conn net.Conn, data []byte) error {
	_ = conn.SetWriteDeadline(time.Now().Add(readTimeout))
	for len(data) > 0 {
		n, err := conn.Write(data)
		if err != nil {
			return err
		}
		data = data[n:]
	}
	return nil
}

func recvExact(conn net.Conn, count int) ([]byte, error) {
	_ = conn.SetReadDeadline(time.Now().Add(readTimeout))
	buf := make([]byte, count)
	_, err := io.ReadFull(conn, buf)
	if err != nil {
		if errors.Is(err, io.EOF) || errors.Is(err, io.ErrUnexpectedEOF) {
			return nil, errors.New("网关关闭了连接")
		}
		return nil, err
	}
	return buf, nil
}

func clearSocketBuffer(conn net.Conn) {
	buf := make([]byte, 1024)
	_ = conn.SetReadDeadline(time.Now().Add(5 * time.Millisecond))
	for {
		n, err := conn.Read(buf)
		if n == 0 || err != nil {
			break
		}
	}
	_ = conn.SetReadDeadline(time.Now().Add(readTimeout))
}

func makeModbusRequest(slaveID, function byte, start, count uint16) []byte {
	frame := make([]byte, 8)
	frame[0] = slaveID
	frame[1] = function
	frame[2] = byte((start >> 8) & 0xFF)
	frame[3] = byte(start & 0xFF)
	frame[4] = byte((count >> 8) & 0xFF)
	frame[5] = byte(count & 0xFF)
	crc := calcCRC(frame[:6])
	frame[6] = byte(crc & 0xFF)
	frame[7] = byte((crc >> 8) & 0xFF)
	return frame
}

func readModbusResponse(conn net.Conn, slaveID, expectedFunc, expectedBytes byte) ([]byte, error) {
	header, err := recvExact(conn, 3)
	if err != nil {
		return nil, err
	}
	responseID, function, byteCount := header[0], header[1], header[2]

	if responseID != slaveID {
		return nil, fmt.Errorf("从站地址不匹配: 收到 %d，预期 %d", responseID, slaveID)
	}
	if function == (expectedFunc | 0x80) {
		_, _ = recvExact(conn, 2) // 读完剩余 2 字节 CRC
		return nil, fmt.Errorf("Modbus 异常响应: 0x%02X", byteCount)
	}
	if function != expectedFunc {
		return nil, fmt.Errorf("功能码不匹配: 0x%02X", function)
	}
	if byteCount != expectedBytes {
		return nil, fmt.Errorf("响应字节数错误: 收到 %d，预期 %d", byteCount, expectedBytes)
	}

	tail, err := recvExact(conn, int(byteCount)+2)
	if err != nil {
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
	if err = sendAll(conn, makeModbusRequest(meterSlaveID, 0x04, 0x012C, 14)); err != nil {
		return 0, 0, 0, err
	}
	resp, err := readModbusResponse(conn, meterSlaveID, 0x04, 28)
	if err != nil {
		return 0, 0, 0, err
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
	if err = sendAll(conn, makeModbusRequest(sensorSlaveID, 0x04, 0, 2)); err != nil {
		return 0, 0, err
	}
	resp, err := readModbusResponse(conn, sensorSlaveID, 0x04, 4)
	if err != nil {
		return 0, 0, err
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

func parseMeterHost() string {
	idx := strings.LastIndex(meterHost, ":")
	if idx == -1 {
		return net.JoinHostPort(strings.TrimSpace(meterHost), "8899")
	}
	host := strings.TrimSpace(meterHost[:idx])
	port := strings.TrimSpace(meterHost[idx+1:])
	return net.JoinHostPort(host, port)
}

func collectHardware(needSensor bool) HardwareResult {
	var result HardwareResult
	addr := parseMeterHost()

	conn, err := net.DialTimeout("tcp", addr, readTimeout)
	if err != nil {
		logMsg("网关连接失败 (%s): %v", meterHost, err)
		return result
	}
	defer conn.Close()

	time.Sleep(200 * time.Millisecond)

	for attempt := 0; attempt < 2; attempt++ {
		totalKwh, voltage, power, err := readMeter(conn)
		if err == nil {
			result.TotalKwh = floatPtr(totalKwh)
			result.Voltage = floatPtr(voltage)
			result.Power = floatPtr(power)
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
		temp, humi, err := readTempHumi(conn)
		if err != nil {
			logMsg("温湿度读取失败: %v", err)
		} else {
			result.Temp = floatPtr(temp)
			result.Humi = floatPtr(humi)
		}
	}

	return result
}

func loadStore() (Store, error) {
	if _, err := os.Stat(jsonPath); os.IsNotExist(err) {
		return Store{BaseKwh: nil, Records: []Record{}}, nil
	}
	data, err := os.ReadFile(jsonPath)
	if err != nil {
		return Store{}, err
	}
	var store Store
	if err := json.Unmarshal(data, &store); err != nil {
		return Store{}, err
	}
	if store.Records == nil {
		return Store{}, errors.New("data.json 格式必须是包含 records 数组的对象")
	}
	return store, nil
}

func writeStore(store Store) error {
	dir := filepath.Dir(jsonPath)
	if err := os.MkdirAll(dir, 0755); err != nil {
		return err
	}
	data, err := json.MarshalIndent(store, "", "  ")
	if err != nil {
		return err
	}
	tempPath := jsonPath + ".tmp"
	f, err := os.OpenFile(tempPath, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, 0644)
	if err != nil {
		return err
	}
	if _, err := f.Write(data); err != nil {
		f.Close()
		return err
	}
	if err := f.Sync(); err != nil {
		f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	return os.Rename(tempPath, jsonPath)
}

func syncAndReadStats(currentMeterKwh *float64, writeDisk bool) StatsResult {
	now := nowCST()
	today := now.Format("2006-01-02")
	monthPrefix := now.Format("2006-01")
	yearPrefix := now.Format("2006")

	store, err := loadStore()
	if err != nil {
		logMsg("JSON 读取失败 (%s): %v", jsonPath, err)
		store = Store{BaseKwh: nil, Records: []Record{}}
	}

	if currentMeterKwh != nil {
		cur := *currentMeterKwh
		if store.BaseKwh == nil {
			store.BaseKwh = floatPtr(roundTo(cur, 2))
		}

		if len(store.Records) > 0 && store.Records[len(store.Records)-1].Date == today {
			last := &store.Records[len(store.Records)-1]
			dailyKwh := math.Max(0.0, cur-last.StartTotal)
			last.EndTotal = roundTo(cur, 2)
			last.DailyKwh = roundTo(dailyKwh, 2)
		} else {
			var startTotal float64
			if len(store.Records) > 0 {
				startTotal = store.Records[len(store.Records)-1].EndTotal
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

	// 1. 按日期升序整理记录，确保同一计费周期内逐日累计顺序准确
	sortedRecords := make([]Record, 0, len(store.Records))
	for _, item := range store.Records {
		if len(item.Date) < 10 {
			continue
		}
		sortedRecords = append(sortedRecords, item)
	}
	sort.Slice(sortedRecords, func(i, j int) bool {
		return sortedRecords[i].Date < sortedRecords[j].Date
	})

	// 2. 按电网供暖/非供暖周期逐日算费，同时按自然年/月/日汇总展示数据（含日历每日电费）
	periodKwhMap := make(map[string]float64)
	dailyCosts := make(map[string]float64)

	var totalUsedKwh, yearKwh, monthKwh, todayKwh float64
	var totalCost, yearCost, monthCost, todayCost float64

	for _, item := range sortedRecords {
		dateStr := item.Date[:10]
		daily := math.Max(0.0, item.DailyKwh)

		periodType, periodID := getBillingPeriod(dateStr)
		prevKwh := periodKwhMap[periodID]
		newKwh := prevKwh + daily
		periodKwhMap[periodID] = newKwh

		dayCost := math.Max(0.0, calcPeriodCost(periodType, newKwh)-calcPeriodCost(periodType, prevKwh))

		totalUsedKwh += daily
		totalCost += dayCost

		if strings.HasPrefix(dateStr, yearPrefix) {
			yearKwh += daily
			yearCost += dayCost
		}
		if strings.HasPrefix(dateStr, monthPrefix) {
			monthKwh += daily
			monthCost += dayCost
			if dateStr < today {
				dailyCosts[dateStr] = roundTo(dayCost, 2)
			}
		}
		if dateStr == today {
			todayKwh = daily
			todayCost = dayCost
		}
	}

	// 3. 根据今天所处周期的累计电量，确定当前实时单价
	todayPeriodType, todayPeriodID := getBillingPeriod(today)
	currentPeriodKwh := periodKwhMap[todayPeriodID]

	return StatsResult{
		TotalKwh:     roundTo(totalUsedKwh, 2),
		YearKwh:      roundTo(yearKwh, 2),
		MonthKwh:     roundTo(monthKwh, 2),
		TodayKwh:     roundTo(todayKwh, 2),
		TotalCost:    roundTo(totalCost, 2),
		YearCost:     roundTo(yearCost, 2),
		MonthCost:    roundTo(monthCost, 2),
		TodayCost:    roundTo(todayCost, 2),
		CurrentPrice: getCurrentTierPrice(todayPeriodType, currentPeriodKwh),
		DailyCosts:   dailyCosts,
	}
}

func getDashboardData(force bool) DashboardData {
	stateLock.Lock()
	defer stateLock.Unlock()

	if !force && cacheData != nil && time.Since(cacheTS) < cacheTTL {
		return *cacheData
	}

	hardware := collectHardware(true)
	stats := syncAndReadStats(hardware.TotalKwh, false)
	ok := hardware.TotalKwh != nil || hardware.Temp != nil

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
		Temp:          hardware.Temp,
		Humi:          hardware.Humi,
		Voltage:       hardware.Voltage,
		Power:         hardware.Power,
		DailyCosts:    stats.DailyCosts,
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

				done := func() bool {
					stateLock.Lock()
					defer stateLock.Unlock()

					hardware := collectHardware(false)
					if hardware.TotalKwh != nil {
						if endOfDay && nowCST().Format("2006-01-02") != targetDate {
							logMsg("23:59 采集完成时已跨天，放弃写入")
							return true
						}
						syncAndReadStats(hardware.TotalKwh, true)
						lastSlot = slot
						logMsg("自动归档成功: %.2f kWh", *hardware.TotalKwh)
						return true
					}
					return false
				}()

				if done {
					break
				}
				time.Sleep(retryDelay)
			}
		}

		time.Sleep(20 * time.Second)
	}
}

const htmlPage = `<!DOCTYPE html>
<html lang="zh-CN">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no">
    <title>家庭数据看板</title>
    <style>
        * { margin: 0; padding: 0; box-sizing: border-box; }

        :root {
            /* 统一控制：日历到横线的距离 === 横线到古诗词的距离 */
            --divider-gap: clamp(12px, 2vh, 18px);
        }

        html, body {
            height: 100%;
            overflow: hidden;
            overscroll-behavior-y: none;
            font-family: -apple-system, BlinkMacSystemFont, "PingFang SC", "Helvetica Neue", Arial, sans-serif;
            background-color: #f5f6f8;
            color: #1f2329;
            -webkit-font-smoothing: antialiased;
        }

        body { display: flex; justify-content: center; }

        .app-container {
            width: 100%;
            max-width: 430px;
            height: 100dvh;
            background-color: #f5f6f8;
            display: flex;
            flex-direction: column;
            padding-bottom: clamp(14px, 2.5vh, 24px);
            overflow: hidden;
        }

        .ptr-bar {
            height: 0;
            overflow: hidden;
            background-color: #1677ff;
            color: rgba(255, 255, 255, 0.85);
            font-size: 13px;
            display: flex;
            align-items: center;
            justify-content: center;
            flex-shrink: 0;
            user-select: none;
            transition: background-color 0.4s ease;
        }

        .ptr-bar.animating { transition: height 0.25s ease, background-color 0.4s ease; }

        .header-blue {
            background: linear-gradient(180deg, #1677ff 0%, #2b85ff 100%);
            color: #ffffff;
            padding: clamp(28px, 5vh, 48px) 20px clamp(52px, 7.5vh, 70px) 20px;
            border-bottom-left-radius: 36px;
            border-bottom-right-radius: 36px;
            text-align: center;
            flex-shrink: 0;
            perspective: 900px;
            transition: background 0.4s ease;
        }

        /* 3D 翻页容器 */
        .flip-panel {
            transition: transform 0.24s cubic-bezier(0.4, 0, 0.2, 1), opacity 0.24s ease;
            transform-style: preserve-3d;
            backface-visibility: hidden;
        }

        .flip-panel.flipping-out {
            transform: rotateX(75deg) scale(0.96);
            opacity: 0.15;
        }

        .flip-panel.flipping-in-prep {
            transform: rotateX(-75deg) scale(0.96);
            opacity: 0.15;
            transition: none;
        }

        .total-label {
            font-size: 13px;
            color: rgba(255, 255, 255, 0.78);
            margin-bottom: 6px;
            letter-spacing: 0.5px;
            cursor: pointer;
            user-select: none;
            -webkit-tap-highlight-color: transparent;
        }

        .total-value {
            font-size: clamp(36px, 6vh, 44px);
            font-weight: 700;
            color: #ffffff;
            line-height: 1.15;
            margin-bottom: clamp(20px, 3.5vh, 30px);
            font-variant-numeric: tabular-nums;
            letter-spacing: -0.5px;
            cursor: pointer;
            user-select: none;
            -webkit-tap-highlight-color: transparent;
            transition: transform 0.12s ease;
        }

        .total-value:active {
            transform: scale(0.96);
        }

        .stats-row {
            display: flex;
            justify-content: space-between;
            align-items: center;
            padding: 0 6px;
        }

        .stat-item {
            flex: 1;
            display: flex;
            flex-direction: column;
            align-items: center;
        }

        .stat-value {
            font-size: 20px;
            font-weight: 600;
            color: #ffffff;
            margin-bottom: 4px;
            font-variant-numeric: tabular-nums;
        }

        .stat-label {
            font-size: 12px;
            color: rgba(255, 255, 255, 0.72);
        }

        .metric-row {
            display: grid;
            grid-template-columns: repeat(3, 1fr);
            align-items: center;
            width: 100%;
        }

        .metric-value {
            font-size: 20px;
            font-weight: 600;
            color: #1f2329;
            font-variant-numeric: tabular-nums;
            line-height: 1.2;
            text-align: center;
            white-space: nowrap;
        }

        .metric-unit {
            font-size: 13px;
            font-weight: 500;
            color: #4e5969;
            margin-left: 2px;
        }

        .metric-center {
            font-size: 13px;
            color: #8c939d;
            display: flex;
            justify-content: center;
            align-items: center;
            gap: 10px;
            white-space: nowrap;
        }

        .metric-divider {
            width: 1px;
            height: 12px;
            background-color: #dcdfe6;
        }

        .env-card {
            background: #ffffff;
            margin: -32px 16px clamp(12px, 2vh, 18px) 16px;
            padding: 18px 10px;
            border-radius: 14px;
            box-shadow: 0 6px 20px rgba(22, 119, 255, 0.08);
            position: relative;
            z-index: 10;
            flex-shrink: 0;
        }

        .main-card {
            background: #ffffff;
            margin: 0 16px;
            padding: clamp(20px, 3vh, 26px) 10px clamp(16px, 2.5vh, 22px) 10px;
            border-radius: 18px;
            box-shadow: 0 2px 12px rgba(0, 0, 0, 0.03);
            flex: 1;
            min-height: 0;
            display: flex;
            flex-direction: column;
        }

        .metrics-group {
            display: flex;
            flex-direction: column;
            flex-shrink: 0;
        }

        /* ====== 极简白底水印月历（自然撑开、稍微靠下、底部与横线精准对称） ====== */
        .minimal-cal-wrap {
            flex: 1;
            min-height: 0;
            margin: clamp(24px, 3.8vh, 36px) 12px var(--divider-gap) 12px;
            display: flex;
            flex-direction: column;
            user-select: none;
        }

        /* 周一到周日：纯白无填充，浅灰字体 */
        .cal-week-header {
            display: grid;
            grid-template-columns: repeat(7, 1fr);
            padding-bottom: 8px;
            border-bottom: 1px solid #f0f1f5;
            flex-shrink: 0;
            font-size: 12px;
            font-weight: 500;
            color: #8c939d;
            text-align: center;
        }

        .cal-days-stage {
            position: relative;
            flex: 1;
            min-height: 0;
            display: flex;
            flex-direction: column;
            padding-top: 10px;
        }

        /* 底层巨幅月份水印（所有月份完全几何居中） */
        .cal-month-watermark {
            position: absolute;
            inset: 0;
            display: flex;
            align-items: center;
            justify-content: center;
            font-size: clamp(110px, 21vh, 160px);
            font-weight: 800;
            color: rgba(22, 119, 255, 0.065);
            line-height: 1;
            pointer-events: none;
            z-index: 1;
            font-variant-numeric: tabular-nums;
        }

        /* 纯数字日期网格：固定 32px 行高，用 space-between 均匀撑开行距，底部零留白 */
        .cal-days-grid {
            position: relative;
            z-index: 2;
            flex: 1;
            min-height: 0;
            display: grid;
            grid-template-columns: repeat(7, 1fr);
            grid-auto-rows: 32px;
            align-content: space-between;
            justify-items: center;
        }

        .cal-cell {
            position: relative;
            width: 32px;
            height: 32px;
            display: flex;
            align-items: center;
            justify-content: center;
            font-size: 15px;
            font-weight: 600;
            color: #1f2329;
            font-variant-numeric: tabular-nums;
            border-radius: 8px;
        }

        /* 过去日期下方的电费（绝对定位，不撑开任何高度） */
        .cal-cost {
            position: absolute;
            top: 27px;
            left: 50%;
            transform: translateX(-50%);
            font-size: 10px;
            font-weight: 400;
            line-height: 1;
            color: #b8bcc4;
            white-space: nowrap;
            pointer-events: none;
        }

        /* 已过去日期：浅灰弱化 */
        .cal-cell.is-past {
            color: #c9cdd4;
            font-weight: 500;
        }

        /* 今天：主题蓝方框高亮 */
        .cal-cell.is-today {
            border: 1.5px solid #1677ff;
            color: #1677ff;
            font-weight: 700;
            background: rgba(22, 119, 255, 0.04);
        }

        /* 虚线横线到古诗词的距离与日历到虚线横线一致 */
        .poetry-box {
            border-top: 1px dashed #ebedf0;
            margin: 0 16px;
            padding-top: var(--divider-gap);
            text-align: center;
            flex-shrink: 0;
        }

        #jinrishici-sentence {
            font-size: 14px;
            font-weight: 400;
            color: #4e5969;
            line-height: 1.6;
            letter-spacing: 0.5px;
        }
    </style>
</head>
<body>

<div class="app-container" id="app">
    <div class="ptr-bar" id="ptr-bar">下拉刷新</div>

    <div class="header-blue" id="header-blue">
        <div class="flip-panel" id="header-flip-panel">
            <div class="total-label" id="total-label-text" onclick="toggleHeaderMode()">累计电费(元)</div>
            <div class="total-value" id="total-cost" onclick="toggleHeaderMode()">--</div>

            <div class="stats-row">
                <div class="stat-item">
                    <div class="stat-value" id="year-cost">--</div>
                    <div class="stat-label">今年</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="month-cost">--</div>
                    <div class="stat-label">本月</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="today-cost">--</div>
                    <div class="stat-label">今天</div>
                </div>
            </div>
        </div>
    </div>

    <div class="env-card">
        <div class="metric-row">
            <div class="metric-value"><span id="temp-val">--</span><span class="metric-unit">°C</span></div>
            <div class="metric-center">
                <span>温度</span>
                <span class="metric-divider"></span>
                <span>湿度</span>
            </div>
            <div class="metric-value"><span id="humi-val">--</span><span class="metric-unit">%</span></div>
        </div>
    </div>

    <div class="main-card">
        <div class="metrics-group">
            <div class="metric-row">
                <div class="metric-value"><span id="voltage-val">--</span><span class="metric-unit">V</span></div>
                <div class="metric-center">
                    <span>电压</span>
                    <span class="metric-divider"></span>
                    <span>负载</span>
                </div>
                <div class="metric-value"><span id="power-val">--</span><span class="metric-unit">W</span></div>
            </div>
        </div>

        <!-- 极简月历 -->
        <div class="minimal-cal-wrap">
            <div class="cal-week-header">
                <span>一</span>
                <span>二</span>
                <span>三</span>
                <span>四</span>
                <span>五</span>
                <span>六</span>
                <span>日</span>
            </div>
            <div class="cal-days-stage">
                <div class="cal-month-watermark" id="cal-month-wm">--</div>
                <div class="cal-days-grid" id="cal-days-grid"></div>
            </div>
        </div>

        <div class="poetry-box">
            <span id="jinrishici-sentence">正在加载今日诗词....</span>
        </div>
    </div>
</div>

<script src="https://sdk.jinrishici.com/v2/browser/jinrishici.js" charset="utf-8" async></script>
<script>
    try { localStorage.removeItem('homedata_ndx_cache'); } catch (e) {}

    const SNAPSHOT_KEY = 'homedata_last_snapshot_v2';
    let headerMode = 'cost';
    let autoRevertTimer = null;
    let isFlipping = false;
    let latestData = null;

    function setVal(id, val, decimals) {
        const el = document.getElementById(id);
        if (!el) return;
        if (val === null || val === undefined || isNaN(val)) {
            el.innerText = '--';
            return;
        }
        el.innerText = decimals !== undefined ? Number(val).toFixed(decimals) : Math.round(Number(val));
    }

    function applyTierTheme(price) {
        const p = Number(price) || 0.56;
        let top = '#1677ff', bottom = '#2b85ff';
        if (p >= 0.80) {
            top = '#cf1322'; bottom = '#f5222d';
        } else if (p >= 0.60) {
            top = '#d46b08'; bottom = '#fa8c16';
        }
        document.getElementById('header-blue').style.background = ` + "`" + `linear-gradient(180deg, ${top} 0%, ${bottom} 100%)` + "`" + `;
        document.getElementById('ptr-bar').style.backgroundColor = top;
        const meta = document.getElementById('theme-color');
        if (meta) meta.setAttribute('content', top);
    }

    function renderHeaderMetrics(d) {
        if (!d) return;
        const isKwh = headerMode === 'kwh';
        document.getElementById('total-label-text').innerText = isKwh ? '累计电量(度)' : '累计电费(元)';

        setVal('total-cost', isKwh ? d.total_kwh : d.total_cost, 2);
        setVal('year-cost',  isKwh ? d.year_kwh  : d.year_cost,  2);
        setVal('month-cost', isKwh ? d.month_kwh : d.month_cost, 2);
        setVal('today-cost', isKwh ? d.today_kwh : d.today_cost, 2);
    }

    function renderAllMetrics(d) {
        if (!d) return;
        latestData = d;

        applyTierTheme(d.electric_price);
        renderHeaderMetrics(d);
        setVal('temp-val', d.temp, 1);
        setVal('humi-val', d.humi, 1);
        setVal('voltage-val', d.voltage, 1);
        setVal('power-val', d.power, 0);
        renderMinimalCalendar();
    }

    function restoreInstantSnapshot() {
        try {
            const raw = localStorage.getItem(SNAPSHOT_KEY);
            if (raw) renderAllMetrics(JSON.parse(raw));
        } catch (e) {}
    }

    function renderMinimalCalendar() {
        const now = new Date();
        const year = now.getFullYear();
        const month = now.getMonth();
        const todayDate = now.getDate();

        document.getElementById('cal-month-wm').innerText = month + 1;

        const firstDayRaw = new Date(year, month, 1).getDay();
        const startOffset = (firstDayRaw + 6) % 7;
        const daysInMonth = new Date(year, month + 1, 0).getDate();
        const totalCells = Math.ceil((startOffset + daysInMonth) / 7) * 7;

        const dailyCosts = (latestData && latestData.daily_costs) ? latestData.daily_costs : {};
        const monthStr = String(month + 1).padStart(2, '0');

        const grid = document.getElementById('cal-days-grid');
        const frag = document.createDocumentFragment();

        for (let i = 0; i < totalCells; i++) {
            const cell = document.createElement('div');
            const dayNum = i - startOffset + 1;

            if (dayNum < 1 || dayNum > daysInMonth) {
                cell.className = 'cal-cell';
            } else {
                let cls = 'cal-cell';
                if (dayNum < todayDate) cls += ' is-past';
                else if (dayNum === todayDate) cls += ' is-today';
                cell.className = cls;
                cell.innerText = dayNum;

                if (dayNum < todayDate) {
                    const dateKey = year + '-' + monthStr + '-' + String(dayNum).padStart(2, '0');
                    if (dailyCosts[dateKey] !== undefined && dailyCosts[dateKey] !== null) {
                        const costEl = document.createElement('span');
                        costEl.className = 'cal-cost';
                        costEl.innerText = Number(dailyCosts[dateKey]).toFixed(2);
                        cell.appendChild(costEl);
                    }
                }
            }
            frag.appendChild(cell);
        }

        grid.innerHTML = '';
        grid.appendChild(frag);
    }

    function flipHeaderTo(targetMode) {
        if (isFlipping || headerMode === targetMode || !latestData) return;
        isFlipping = true;

        if (autoRevertTimer) {
            clearTimeout(autoRevertTimer);
            autoRevertTimer = null;
        }

        const panel = document.getElementById('header-flip-panel');
        panel.classList.add('flipping-out');

        setTimeout(() => {
            headerMode = targetMode;
            renderHeaderMetrics(latestData);

            panel.classList.remove('flipping-out');
            panel.classList.add('flipping-in-prep');

            requestAnimationFrame(() => {
                requestAnimationFrame(() => {
                    panel.classList.remove('flipping-in-prep');
                    setTimeout(() => { isFlipping = false; }, 240);
                });
            });

            if (headerMode === 'kwh') {
                autoRevertTimer = setTimeout(() => { flipHeaderTo('cost'); }, 5000);
            }
        }, 230);
    }

    function toggleHeaderMode() {
        flipHeaderTo(headerMode === 'cost' ? 'kwh' : 'cost');
    }

    async function loadData(force = false) {
        const controller = new AbortController();
        const timer = setTimeout(() => controller.abort(), 10000);

        try {
            const url = '/api/data?t=' + Date.now() + (force ? '&force=1' : '');
            const resp = await fetch(url, { signal: controller.signal });
            if (!resp.ok) return false;

            const d = await resp.json();
            if (!d.ok) return false;

            renderAllMetrics(d);
            try { localStorage.setItem(SNAPSHOT_KEY, JSON.stringify(d)); } catch (e) {}
            return true;
        } catch (e) {
            console.error('数据获取失败:', e);
            return false;
        } finally {
            clearTimeout(timer);
        }
    }

    const ptrBar = document.getElementById('ptr-bar');
    let startY = 0;
    let pullHeight = 0;
    let isRefreshing = false;

    function resetPtrBar() {
        ptrBar.classList.add('animating');
        ptrBar.style.height = '0px';
        pullHeight = 0;
    }

    document.addEventListener('touchstart', (e) => {
        if (isRefreshing) return;
        startY = e.touches[0].clientY;
        pullHeight = 0;
        ptrBar.classList.remove('animating');
    }, { passive: true });

    document.addEventListener('touchmove', (e) => {
        if (isRefreshing) return;
        const dy = e.touches[0].clientY - startY;
        if (dy > 0) {
            e.preventDefault();
            pullHeight = Math.min(dy * 0.45, 72);
            ptrBar.style.height = pullHeight + 'px';
            ptrBar.innerText = pullHeight >= 45 ? '释放立即刷新' : '下拉刷新';
        }
    }, { passive: false });

    document.addEventListener('touchend', async () => {
        if (isRefreshing) return;
        ptrBar.classList.add('animating');

        if (pullHeight >= 45) {
            isRefreshing = true;
            ptrBar.style.height = '42px';
            ptrBar.innerText = '正在采集数据...';

            renderMinimalCalendar();
            const ok = await loadData(true);
            ptrBar.innerText = ok ? '刷新成功' : '采集失败';

            setTimeout(() => {
                ptrBar.style.height = '0px';
                setTimeout(() => { isRefreshing = false; }, 250);
            }, 450);
        } else {
            ptrBar.style.height = '0px';
        }
        pullHeight = 0;
    });

    document.addEventListener('touchcancel', () => {
        if (isRefreshing) return;
        resetPtrBar();
    });

    renderMinimalCalendar();
    restoreInstantSnapshot();
    loadData();
</script>
</body>
</html>`

func handleRequest(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		http.Error(w, "Method Not Allowed", http.StatusMethodNotAllowed)
		return
	}

	switch r.URL.Path {
	case "/", "/index.html":
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		_, _ = io.WriteString(w, htmlPage)
	case "/api/data":
		force := r.URL.Query().Get("force") == "1"
		payload := getDashboardData(force)
		body, err := json.Marshal(payload)
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_, _ = w.Write(body)
	default:
		http.NotFound(w, r)
	}
}

func main() {
	if envDir := os.Getenv("DATA_DIR"); envDir != "" {
		baseDir = envDir
	} else if exePath, err := os.Executable(); err == nil {
		baseDir = filepath.Dir(exePath)
	} else {
		baseDir = "."
	}
	jsonPath = filepath.Join(baseDir, "data.json")

	logMsg("启动目录: %s", baseDir)
	logMsg("数据文件: %s", jsonPath)
	logMsg("网关: %s", meterHost)
	logMsg("访问端口: %d", webPort)

	go backgroundRecorder()

	server := &http.Server{
		Addr:    fmt.Sprintf("0.0.0.0:%d", webPort),
		Handler: http.HandlerFunc(handleRequest),
	}

	stop := make(chan os.Signal, 1)
	signal.Notify(stop, syscall.SIGINT, syscall.SIGTERM)

	go func() {
		if err := server.ListenAndServe(); err != nil && !errors.Is(err, http.ErrServerClosed) {
			logMsg("服务启动失败: %v", err)
			os.Exit(1)
		}
	}()

	<-stop
	logMsg("服务已停止")
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
	defer cancel()
	_ = server.Shutdown(ctx)
}
