import Lsc.Dump
import Lsc.Codegen
import Lsc.Elf
open Lean IR

def readSources (fs : List String) : IO String := do
  let mut s := ""
  for f in fs do s := s ++ (← IO.FS.readFile f) ++ "\n"
  return s

def main (args : List String) : IO UInt32 := do
  match args with
  | "dump" :: fs =>
    let decls ← Lsc.frontendIR (← readSources fs) "prog.lean"
    for d in decls do IO.println (format d)
    return 0
  | "build" :: out :: fs =>
    -- program = rt/Intrinsics.lean ++ user files ++ rt/Runtime.lean
    let src ← readSources (["rt/Intrinsics.lean"] ++ fs ++ ["rt/Runtime.lean"])
    let decls ← Lsc.frontendIR src "prog.lean"
    match Lsc.CG.compileProgram decls with
    | .error e => IO.eprintln s!"lsc: {e}"; return 1
    | .ok img =>
      IO.FS.writeBinFile out (Lsc.Elf.mkExec img)
      IO.Process.run { cmd := "chmod", args := #["+x", out] } |> discard
      IO.println s!"lsc: wrote {out} ({img.size + Lsc.Elf.hdrSize} bytes, {decls.size} IR decls in module)"
      return 0
  | _ => IO.eprintln "usage: lsc dump <files..> | lsc build <out> <files..>"; return 1
