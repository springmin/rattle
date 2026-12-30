import Lake
open Lake DSL

package «arm64-run» where
  -- The runner is a single large generated C translation unit; -O0 keeps
  -- incremental model builds practical (clang -O3 on Main.c takes hours).
  buildType := .debug

require «arm64-user» from "../arm64-user/lean"

@[default_target]
lean_exe «arm64-run» where
  root := `Main
