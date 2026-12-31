"""Structured little-endian ABI client, deterministic C99 builder, and benchmark helper."""
from __future__ import annotations

import hashlib
import platform
import shutil
import statistics
import struct
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ABI_MAGIC = b"CRST"
ABI_VERSION = 1
REQ_FMT = "<4sHHQQQ"
RES_FMT = "<4sHHQQ"
REQ_LEN = struct.calcsize(REQ_FMT)  # 32 bytes
RES_LEN = struct.calcsize(RES_FMT)  # 24 bytes

OP_REMAINING = 1
OP_COMPLETE = 2
OP_AGREES = 3

ABI_OK = 0
ABI_ERR_BAD_MAGIC = 1
ABI_ERR_BAD_VERSION = 2
ABI_ERR_UNSUPPORTED_OP = 3
ABI_ERR_BAD_LENGTH = 4
ABI_ERR_DOMAIN_OR_OVERFLOW = 5


def encode_request(opcode: int, a: int, b: int, c: int = 0, *, magic: bytes = ABI_MAGIC, version: int = ABI_VERSION) -> bytes:
    return struct.pack(REQ_FMT, magic, version, opcode, a, b, c)


def decode_response(raw: bytes) -> tuple[bytes, int, int, int, int]:
    if len(raw) != RES_LEN:
        raise ValueError(f"expected {RES_LEN}-byte ABI response, got {len(raw)}")
    return struct.unpack(RES_FMT, raw)


def build_abi_host(out_path: Path, *, compiler: str | None = None) -> dict[str, object]:
    cc = compiler or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("no C99 compiler found on PATH")
    src = HERE / "abi_host.c"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    cmd = [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(out_path)]
    t0 = time.perf_counter()
    subprocess.run(cmd, check=True)
    build_ms = (time.perf_counter() - t0) * 1000.0
    data = out_path.read_bytes()
    return {
        "binary": str(out_path),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "compiler": cc,
        "architecture": platform.machine(),
        "build_ms": round(build_ms, 2),
    }


def call_abi(binary: Path, payload: bytes) -> tuple[int, tuple[bytes, int, int, int, int]]:
    proc = subprocess.run([str(binary)], input=payload, capture_output=True, timeout=10)
    return proc.returncode, decode_response(proc.stdout)


def benchmark_abi(binary: Path, iterations: int = 50) -> dict[str, float]:
    req = encode_request(OP_AGREES, 192, 160, 32)
    samples_ms: list[float] = []
    for _ in range(iterations):
        t0 = time.perf_counter()
        rc, (_, _, status, val, _) = call_abi(binary, req)
        dt = (time.perf_counter() - t0) * 1000.0
        if rc != 0 or status != ABI_OK or val != 1:
            raise RuntimeError(f"ABI benchmark call failed: rc={rc} status={status} val={val}")
        samples_ms.append(dt)
    samples_ms.sort()
    p50 = statistics.median(samples_ms)
    p95 = samples_ms[min(len(samples_ms) - 1, int(len(samples_ms) * 0.95))]
    p99 = samples_ms[min(len(samples_ms) - 1, int(len(samples_ms) * 0.99))]
    return {
        "iterations": iterations,
        "cold_ms": round(samples_ms[0], 3),
        "p50_ms": round(p50, 3),
        "p95_ms": round(p95, 3),
        "p99_ms": round(p99, 3),
    }
