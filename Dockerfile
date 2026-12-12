FROM scratch
ENV DATA_DIR=/data
COPY homedata-amd64 /homedata
ENTRYPOINT ["/homedata"]
