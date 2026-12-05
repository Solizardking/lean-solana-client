# Mainnet vote loop for the Lean Solana client (PHASE5-SLICE2.md).
# Build context = repo root:  fly deploy . --config deploy/vote/fly.toml
# out/lsc-vote is compiled from source here (elan -> lean-toolchain -> lake
# build lsc -> scripts/build_vote.sh) and the Tower / init / switch / vote
# byte-anchor tests run during the build, failing the image on any mismatch.
# No prebuilt binaries are copied in and NO SECRETS are baked in: keys and the
# RPC URL arrive as Fly secrets at run time (see entrypoint.sh).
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
COPY scripts scripts
COPY tests tests
# byte-anchored tests (each FAILs the build on any mismatch), then the driver
RUN bash tests/run_vote.sh && bash tests/run_tower.sh && bash tests/run_init.sh \
    && bash tests/run_switch.sh
RUN bash scripts/build_vote.sh && sha256sum out/lsc-vote | tee out/lsc-vote.sha256

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates python3 \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY --from=build /src/out/lsc-vote /src/out/lsc-vote.sha256 out/
COPY scripts/vote_loop.py scripts/vote_loop.py
COPY deploy/vote/entrypoint.sh /app/entrypoint.sh
COPY deploy/vote/status_server.py /app/status_server.py
# wallets on tmpfs (written by the entrypoint from secrets), tower on the volume
ENV PYTHONUNBUFFERED=1 \
    LEAN_WALLETS_DIR=/dev/shm/lean-wallets \
    LEAN_VOTE_STATE_DIR=/data/lean-vote-state
# Dry-run loop. Arming needs BOTH --live and LEAN_VOTE_LIVE=1; neither is set here.
ENTRYPOINT ["/app/entrypoint.sh"]
CMD ["run", "--loop", "1000000", "--sleep", "20"]
