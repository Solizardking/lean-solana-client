/-! Static ELF64 writer (x86-64, ET_EXEC, one PT_LOAD, no interpreter, no dynamic section). -/
namespace Lsc.Elf

def le (n w : Nat) : List UInt8 := (List.range w).map fun i => ((n >>> (8*i)) % 256).toUInt8

def baseAddr : Nat := 0x400000
def hdrSize : Nat := 64 + 56

/-- `image` is code+data; its byte 0 is the entry point. -/
def mkExec (image : ByteArray) : ByteArray :=
  let total := hdrSize + image.size
  let entry := baseAddr + hdrSize
  let ehdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ le 0 8 ++   -- ELFCLASS64, LSB, SYSV
    le 2 2 ++ le 0x3E 2 ++ le 1 4 ++                     -- ET_EXEC, EM_X86_64, EV_CURRENT
    le entry 8 ++ le 64 8 ++ le 0 8 ++                   -- e_entry, e_phoff, e_shoff
    le 0 4 ++ le 64 2 ++ le 56 2 ++ le 1 2 ++            -- flags, ehsize, phentsize, phnum
    le 64 2 ++ le 0 2 ++ le 0 2                          -- shentsize, shnum, shstrndx
  let phdr : List UInt8 :=
    le 1 4 ++ le 7 4 ++                                  -- PT_LOAD, PF_R|PF_W|PF_X
    le 0 8 ++ le baseAddr 8 ++ le baseAddr 8 ++          -- offset, vaddr, paddr
    le total 8 ++ le total 8 ++ le 0x1000 8              -- filesz, memsz, align
  (ByteArray.mk (ehdr ++ phdr).toArray) ++ image

end Lsc.Elf
