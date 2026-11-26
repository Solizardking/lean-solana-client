import Lake
open Lake DSL

package lsc

lean_lib Lsc

@[default_target]
lean_exe lsc where
  root := `Main
  supportInterpreter := true
