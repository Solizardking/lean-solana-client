# Cloud image for the lean client demo app server (Render/Railway).
# Root copy of demo/Dockerfile.appserver so repo-root Docker builds
# (e.g. the Render service) pick it up by default.
# Build context = repo root:
#   docker build -f demo/Dockerfile.appserver .
# Serves the landing site + HABIT//CHECK at /check, the Lean explorer
# MCP at /mcp, and the PQ key registry read path at /pq/registry.
# Pure stdlib Python; no secrets. Solana RPC endpoints default to the
# public cluster endpoints; override with PQ_RPC_MAINNET / PQ_RPC_DEVNET.
FROM python:3.13-slim
WORKDIR /app
COPY demo/app_server.py demo/check.py demo/check_page.py demo/pq_registry.py ./
COPY demo/static/ static/
ENV PYTHONUNBUFFERED=1
EXPOSE 8080
CMD ["python3", "app_server.py"]
