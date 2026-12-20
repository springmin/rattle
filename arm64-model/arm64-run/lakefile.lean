import Lake
open Lake DSL

package «arm64-run»

require «arm64-user» from "../arm64-user/lean"

@[default_target]
lean_exe «arm64-run» where
  root := `Main
