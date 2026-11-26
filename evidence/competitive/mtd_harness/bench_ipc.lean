import Ipc
import BenchUtil

def popBusy (r : Ipc.Ring) : IO Ipc.Msg := do
  let mut m := (← r.pop)
  while m.isNone do
    Mem.pause
    m := (← r.pop)
  return m.get!

def popFutex (r : Ipc.Ring) : IO Ipc.Msg := do
  let mut m := (← r.recv 1000)
  while m.isNone do
    m := (← r.recv 1000)
  return m.get!

def getMsg (r : Ipc.Ring) (fx : Bool) : IO Ipc.Msg :=
  if fx then popFutex r else popBusy r

def sendMsg (r : Ipc.Ring) (tag : UInt64) : IO Unit := do
  let mut ok ← r.push tag ByteArray.empty
  while !ok do
    Mem.pause
    ok ← r.push tag ByteArray.empty

def echo (a b : Ipc.Ring) (fx : Bool) (n : Nat) : IO Unit := do
  for _ in [0:n] do
    let m ← getMsg a fx
    sendMsg b m.tag

def sink (a : Ipc.Ring) (m : Ipc.Metrics) (fx : Bool) (n : Nat) : IO Unit := do
  let mut sum : UInt64 := 0
  for _ in [0:n] do
    let x ← getMsg a fx
    sum := sum + x.tag
  m.set 0 sum
  m.set 1 1

def ping (name : String) (fx : Bool) (n : Nat) : IO Unit := do
  let wa ← Ipc.Waiter.create
  let wb ← Ipc.Waiter.create
  let a ← Ipc.Ring.create 1024 64 wa
  let b ← Ipc.Ring.create 1024 64 wb
  let warm := 20000
  let pid ← Sys.fork
  if pid == 0 then
    B.pin 4
    echo a b fx (n + warm)
    Sys.exit 0
  for i in [0:warm] do
    sendMsg a i.toUInt64
    let _ ← getMsg b fx
  let t0 ← B.nowNs
  let mut bad := 0
  for i in [0:n] do
    sendMsg a i.toUInt64
    let m ← getMsg b fx
    if m.tag != i.toUInt64 then
      bad := bad + 1
  let t1 ← B.nowNs
  let _ ← Sys.reapChild
  let tot := t1 - t0
  IO.println s!"{name} rtt_mean_ns={tot / n.toUInt64} roundtrips_per_s={n.toUInt64 * 1000000000 / tot} bad={bad}"

def stream (name : String) (fx : Bool) (n : Nat) : IO Unit := do
  let wa ← Ipc.Waiter.create
  let a ← Ipc.Ring.create 1024 64 wa
  let m ← Ipc.Metrics.create
  let pid ← Sys.fork
  if pid == 0 then
    B.pin 4
    sink a m fx n
    Sys.exit 0
  let t0 ← B.nowNs
  for i in [0:n] do
    sendMsg a i.toUInt64
  while (← m.get 1) == 0 do
    Mem.pause
  let t1 ← B.nowNs
  let _ ← Sys.reapChild
  let tot := t1 - t0
  let sum ← m.get 0
  let nn := n.toUInt64
  let ok := sum == nn * (nn - 1) / 2
  IO.println s!"{name} msgs_per_s={nn * 1000000000 / tot} ns_per_msg_x10={tot * 10 / nn} checksum={if ok then "ok" else "BAD"}"

def main : IO Unit := do
  B.pin 2
  ping "mtd pingpong busy-poll " false 1000000
  ping "mtd pingpong futex     " true 200000
  stream "mtd stream busy-poll   " false 10000000
  stream "mtd stream futex       " true 10000000
