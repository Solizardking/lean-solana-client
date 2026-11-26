# Phase 1: crypto (in progress)

Goal: SHA-256 and SHA-512 on `ByteArray` (FIPS 180-4 vectors), ed25519 sign and verify (all RFC 8032 §7.1 vectors, plus rejection of a tampered signature), SIMD intrinsics, and benchmarks against reference implementations.

Status: work in progress. Results land here with real numbers as each step is committed.
