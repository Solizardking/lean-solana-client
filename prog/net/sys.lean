/-! Linux UDP socket syscalls (x86-64 numbers), clock and entropy. No libc. Pointers are raw;
  every call is token-threaded. -/
namespace Sys
open LSC

def isErr (r : UInt64) : Bool := r > 0xFFFFFFFFFFFFF000

/-- sockaddr_in at `sa`: AF_INET, port (host order), IPv4 address given as 4 network-order bytes at `ip` -/
def sockaddr (sa ip port w : UInt64) : UInt64 :=
  let w := store64 sa 0 w
  let w := store64 (sa + 8) 0 w
  let w := store16 sa 2 w
  let w := store8 (sa + 2) (port >>> 8) w
  let w := store8 (sa + 3) (port &&& 255) w
  let a := load32 ip w
  store32 (sa + 4) a a

/-- socket(AF_INET, SOCK_DGRAM, 0) + connect(sa): returns fd (or -errno) -/
def udpConnect (sa w : UInt64) : UInt64 :=
  let fd := syscall6 41 2 2 0 0 0 0 w
  if isErr fd then fd else
    let r := syscall6 42 fd sa 16 0 0 0 fd
    if isErr r then r else after r fd

/-- setsockopt(fd, SOL_SOCKET, opt, &v, 4) using 8 bytes of scratch at sc -/
def setOpt (fd opt v sc w : UInt64) : UInt64 :=
  let w := store32 sc v w
  syscall6 54 fd 1 opt sc 4 0 w

def send (fd p n w : UInt64) : UInt64 := syscall6 44 fd p n 0 0 0 w
/-- non-blocking recv (MSG_DONTWAIT); returns length or -errno -/
def recv (fd p n w : UInt64) : UInt64 := syscall6 45 fd p n 0x40 0 0 w
/-- poll one fd for POLLIN with a millisecond timeout; returns >0 if readable -/
def pollIn (fd pfd ms w : UInt64) : UInt64 :=
  let w := store32 pfd fd w
  let w := store32 (pfd + 4) 1 w
  syscall6 7 pfd 1 ms 0 0 0 w
def getrandom (p n w : UInt64) : UInt64 := syscall6 318 p n 0 0 0 0 w
def nowNs (sc w : UInt64) : UInt64 :=
  let r := syscall6 228 1 sc 0 0 0 0 w
  let s := load64 sc r
  let ns := load64 (sc + 8) s
  s * 1000000000 + ns
def exit (code w : UInt64) : UInt64 := syscall6 60 code 0 0 0 0 0 w
end Sys
