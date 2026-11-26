/-! Static ELF64 writer (x86-64, ET_EXEC, one PT_LOAD, no interpreter, no dynamic section). -/
namespace Lsc.Elf

def le (n w : Nat) : List UInt8 := (List.range w).map fun i => ((n >>> (8*i)) % 256).toUInt8

def baseAddr : Nat := 0x400000
def hdrSize : Nat := 64 + 56 * 2
def bssSize : Nat := 65536

/-- `image` = code + rodata, byte 0 is the entry point; its end is page-aligned (in file offsets).
    Segment 1: R+X  [0, hdr+image)  — headers, code, string literals.
    Segment 2: R+W  bss of `bssSize` bytes right after it (globals: heap pointer, scratch).
    No segment is writable and executable. -/
def mkExec (image : ByteArray) : ByteArray :=
  let textSz := hdrSize + image.size
  let entry := baseAddr + hdrSize
  let ehdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ le 0 8 ++   -- ELFCLASS64, LSB, SYSV
    le 2 2 ++ le 0x3E 2 ++ le 1 4 ++                     -- ET_EXEC, EM_X86_64, EV_CURRENT
    le entry 8 ++ le 64 8 ++ le 0 8 ++                   -- e_entry, e_phoff, e_shoff
    le 0 4 ++ le 64 2 ++ le 56 2 ++ le 2 2 ++            -- flags, ehsize, phentsize, phnum
    le 64 2 ++ le 0 2 ++ le 0 2                          -- shentsize, shnum, shstrndx
  let text : List UInt8 :=
    le 1 4 ++ le 5 4 ++                                  -- PT_LOAD, PF_R|PF_X
    le 0 8 ++ le baseAddr 8 ++ le baseAddr 8 ++
    le textSz 8 ++ le textSz 8 ++ le 0x1000 8
  let data : List UInt8 :=
    le 1 4 ++ le 6 4 ++                                  -- PT_LOAD, PF_R|PF_W
    le textSz 8 ++ le (baseAddr + textSz) 8 ++ le (baseAddr + textSz) 8 ++
    le 0 8 ++ le bssSize 8 ++ le 0x1000 8                -- filesz 0, memsz = bss
  (ByteArray.mk (ehdr ++ text ++ data).toArray) ++ image

end Lsc.Elf
