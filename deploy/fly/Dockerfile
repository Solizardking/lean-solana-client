# Lean gossip client for the live mainnet capture (GOSSIP-LIVE-RUNBOOK.md).
# Build context = repo root:  fly deploy . --config deploy/fly/fly.toml
# ./out/gossip is compiled from source here (elan -> lean-toolchain -> lake
# build lsc -> lsc build), and the wire vectors + loopback run during the
# build. No prebuilt binaries are copied in; no secrets.
FROM debian:bookworm-slim AS build
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git python3 \
    && rm -rf /var/lib/apt/lists/*
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /src
COPY lean-toolchain lakefile.lean lake-manifest.json Main.lean ./
COPY Lsc Lsc
COPY Poc Poc
RUN lake build lsc
COPY prog prog
# lsc build wraps every program in rt/Intrinsics.lean and rt/Runtime.lean
COPY rt rt
COPY scripts/gen_gossip_strdata.py scripts/gen_gossip_expected.py scripts/
COPY tests tests
# builds out/gossip_vectors, out/udp_probe, out/gossip and fails the image on any FAIL
RUN bash tests/run_gossip.sh && sha256sum out/gossip | tee out/gossip.sha256

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates python3 python3-cryptography \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY --from=build /src/out/gossip /src/out/gossip.sha256 out/
COPY tests/gossip/advertised_peer.py tests/gossip/advertised_peer.py
COPY deploy/gossip_capture.py deploy/status_server.py deploy/
ARG GIT_COMMIT=""
ENV GIT_COMMIT=$GIT_COMMIT PYTHONUNBUFFERED=1 EVIDENCE_DIR=/app/evidence
# Pre-flight: the local advertised-endpoint peer test (needs free UDP 8001,
# so it runs before the capture binds it), then the live capture loop.
# status_server.py is a read-only HTTP sidecar (TCP 8080, /healthz + /status); the UDP capture is unchanged.
CMD ["sh", "-c", "python3 tests/gossip/advertised_peer.py; (while :; do python3 deploy/status_server.py; sleep 2; done) & exec python3 deploy/gossip_capture.py --loop"]
