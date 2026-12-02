import Lsc.Dump
import Lsc.Codegen
import Lsc.Elf
import Lsc.Effects
import Lsc.Inline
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
  | "build" :: "--no-ra" :: out :: fs => build out fs true false false
  | "build" :: "--no-inline" :: out :: fs => build out fs true true false
  | "build" :: out :: fs => build out fs true true true
  | "build-unchecked" :: out :: fs => build out fs false true true   -- for demonstrating the hazard only
  | _ => IO.eprintln "usage: lsc dump <files..> | lsc build <out> <files..>"; return 1
where
  build (out : String) (fs : List String) (check useRA useInline : Bool) : IO UInt32 := do
    -- program = rt/Intrinsics.lean ++ user files ++ rt/Runtime.lean
    let src ← readSources (["rt/Intrinsics.lean"] ++ fs ++ ["rt/Runtime.lean"])
    let (env, decls) ← Lsc.frontendEnv src "prog.lean"
    let fdecls := decls.filterMap fun d => match d with | .fdecl f .. => some f | _ => none
    let srcNames := fdecls.filter (fun n => !(n.toString.endsWith "._boxed"))
    let e1 ← Lsc.Effects.checkLCNF env decls srcNames
    let e2 := Lsc.Effects.checkIRDecls decls fdecls
    if check && e1.size + e2.size > 0 then
      for e in e1 ++ e2 do IO.eprintln s!"lsc: effect-safety: {e}"
      return 2
    let decls := Lsc.addBoxedWrappers env decls
    let decls := if useInline then Lsc.Inline.run decls else decls
    match Lsc.CG.compileProgram decls Lsc.Elf.hdrSize (useRA := useRA) with
    | .error e => IO.eprintln s!"lsc: {e}"; return 1
    | .ok (img, syms) =>
      IO.FS.writeBinFile out (Lsc.Elf.mkExec img)
      IO.FS.writeFile (out ++ ".map") (String.join (syms.toList.map fun (o, n) =>
        s!"{String.ofList (Nat.toDigits 16 (Lsc.Elf.baseAddr + Lsc.Elf.hdrSize + o))} {n}\n"))
      IO.Process.run { cmd := "chmod", args := #["+x", out] } |> discard
      IO.println s!"lsc: wrote {out} ({img.size + Lsc.Elf.hdrSize} bytes, {decls.size} IR decls in module)"
      return 0
