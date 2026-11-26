#!/usr/bin/env bash
# Interleaved, same machine, same session. 5 rounds. Ours pins itself (CPU 2, child CPU 4); MTD harness pins the same CPUs.
set -u
cd "$(dirname "$0")"
echo "# session $(date '+%F %T %Z') host=$(hostname) nproc=$(nproc) load=$(cut -d' ' -f1-3 /proc/loadavg)"
grep -m1 'model name' /proc/cpuinfo
for r in 1 2 3 4 5; do
  echo "## round $r load=$(cut -d' ' -f1-3 /proc/loadavg)"
  echo "-- ours sha";  ./ours/bench_sha
  echo "-- ours sha x8"; ./ours/bench_x8
  echo "-- mtd sha";   ./mtd/bench_sha
  echo "-- ours ed";   ./ours/bench_ed < ours/ed1.bin
  echo "-- mtd ed";    ./mtd/bench_ed
  echo "-- ours ipc";  ./ours/pingpong
  echo "-- mtd ipc";   ./mtd/bench_ipc
done
echo "-- openssl reference (not linked into either)"
taskset -c 2 openssl speed -seconds 2 -bytes 16384 sha256 sha512 2>/dev/null | tail -3
