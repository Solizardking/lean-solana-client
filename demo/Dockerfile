# Cloud image for the live demo (Railway). Build context = repo root:
#   docker build -f demo/Dockerfile .
# Ships the prebuilt, deterministic lsc ELFs from demo/bin (checksums verified), builds the
# gcc -O2 reference ring, and installs the openssl/libsodium Python bindings. No secrets.
FROM python:3.13-slim AS cbuild
RUN apt-get update && apt-get install -y --no-install-recommends gcc libc6-dev && rm -rf /var/lib/apt/lists/*
COPY demo/c/ring_live.c /src/ring_live.c
RUN gcc -O2 -o /src/ring_live_c /src/ring_live.c

FROM python:3.13-slim
RUN pip install --no-cache-dir "pynacl==1.6.2" "cryptography>=44"
WORKDIR /app
COPY lean-toolchain ./
COPY demo/ demo/
COPY poc/web/ poc/web/
COPY visuals/live-demo.mp4 visuals/live-demo.mp4
RUN mkdir -p out && cd demo/bin && sha256sum -c SHA256SUMS && cp live_ring live_crypto gossip /app/out/ && chmod +x /app/out/*
COPY --from=cbuild /src/ring_live_c /app/out/ring_live_c
ENV HOST=0.0.0.0 DEMO_CLOUD=1 PYTHONUNBUFFERED=1
EXPOSE 8787
CMD ["python3", "demo/server.py"]
