# syntax=docker/dockerfile:1.7
# Lean Solana client MCP service (musebook-lean-poc). Everything the tools run is built here from source
# and the image build FAILS on any proof / vector mismatch. No secrets are baked in.
FROM rust:1-slim-bookworm AS diff
WORKDIR /w
COPY sos/oracle/sbpf-diff ./sbpf-diff
RUN cargo build --release --locked --manifest-path sbpf-diff/Cargo.toml

FROM ubuntu:24.04
SHELL ["/bin/bash", "-o", "pipefail", "-c"]
ENV DEBIAN_FRONTEND=noninteractive ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH PYTHONUNBUFFERED=1
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git python3 xz-utils python3-cryptography python3-nacl \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /opt/lean
COPY sos/lean-toolchain /tmp/lean-toolchain
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain "$(cat /tmp/lean-toolchain)" --no-modify-path \
 && lean --version

# --- solanaOS-lean: theorems, sBPF semantics, differential oracle (Lean side)
COPY sos /opt/lean/sos
RUN mkdir -p /opt/lean/evidence && cd /opt/lean/sos \
 && python3 scripts/check-sorry.py | tee /opt/lean/evidence/sorry-gate.txt \
 && lake build sbpf-oracle Sbpf Poc proofs 2>&1 | tail -5 \
 && bash scripts/check-axioms.sh | tee /opt/lean/evidence/axiom-audit.txt \
 && ./.lake/build/bin/sbpf-oracle selftest

# --- lean-solana-client: lsc compiler, byte-anchored vote/tower/init/switch vectors
COPY lsc /opt/lean/lsc
RUN cd /opt/lean/lsc && lake build lsc 2>&1 | tail -3 \
 && { bash tests/run_vote.sh && bash tests/run_tower.sh && bash tests/run_init.sh && bash tests/run_switch.sh; } | tee /opt/lean/evidence/vote-tests.txt \
 && ! grep -q '^FAIL' /opt/lean/evidence/vote-tests.txt \
 && (cd demo/bin && sha256sum -c SHA256SUMS) && cp demo/bin/live_crypto demo/bin/live_ring demo/bin/gossip out/ \
 && chmod +x out/*

COPY --from=diff /w/sbpf-diff/target/release/sbpf-diff /opt/lean/bin/sbpf-diff
COPY server /opt/lean/server
COPY pocweb /opt/lean/pocweb
COPY build-info.json /opt/lean/build-info.json
RUN useradd -r -m -d /home/app app && chmod -R a+rX /opt/lean /opt/elan && rm -rf /opt/lean/sos/.git /opt/lean/lsc/.lake/packages
USER app
ENV SOS_DIR=/opt/lean/sos LSC_DIR=/opt/lean/lsc DIFF_BIN=/opt/lean/bin/sbpf-diff EVIDENCE_DIR=/opt/lean/evidence PORT=8080
EXPOSE 8080
CMD ["python3", "/opt/lean/server/server.py"]
