-- tests/gossip/probe.lean -- raw UDP syscall probe: prints the return value
-- of socket/bind/sendto/poll/recvfrom on loopback so an environment block
-- (e.g. EPERM from a seccomp profile) is distinguishable from a codec bug.

open PP

def lsc_main (w : UInt64) : UInt64 :=
  let auxB := bytesAlloc 4096 w
  let aux := bytesPtr auxB w
  let fdA := Net.udpSocket aux
  let w := writeStr 1 "socket A fd=" fdA
  let w := printU64 fdA w
  let w := writeStr 1 "\n" w
  let br := Net.bindAddr fdA aux 0x7F000001 19721 w
  let w := writeStr 1 "bind A -> " br
  let w := printU64 br w
  let w := writeStr 1 "\n" w
  let fdB := Net.udpSocket w
  let w := writeStr 1 "socket B fd=" fdB
  let w := printU64 fdB w
  let w := writeStr 1 "\n" w
  let br2 := Net.bindAddr fdB aux 0x7F000001 19722 w
  let w := writeStr 1 "bind B -> " br2
  let w := printU64 br2 w
  let w := writeStr 1 "\n" w
  let w := store64 (aux + 1024) 0x1122334455667788 w
  let sent := Net.sendTo fdA (aux + 1024) 8 aux 0x7F000001 19722 w
  let w := writeStr 1 "sendto A->B -> " sent
  let w := printU64 sent w
  let w := writeStr 1 "\n" w
  let pr := Net.pollIn fdB (aux + 64) 2000 w
  let w := writeStr 1 "poll B -> " pr
  let w := printU64 pr w
  let w := writeStr 1 "\n" w
  let n := Net.recvFrom fdB (aux + 2048) 64 (aux + 128) (aux + 144) w
  let w := writeStr 1 "recvfrom B -> " n
  let w := printU64 n w
  let w := writeStr 1 "\n" w
  let v := load64 (aux + 2048) w
  let w := writeStr 1 "payload[0..8) as u64 = " v
  let w := printU64 v w
  let w := writeStr 1 "\n" w
  after w 0
