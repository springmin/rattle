import Lake
import Lake.CLI.Build
open Lake DSL

package «arm64-model»

require arm64 from "arm64/lean"
require «arm64-user» from "arm64-user/lean"
require «arm64-run» from "arm64-run"
require «arm64-demo» from "arm64-demo"

@[default_target]
target all : Unit := do
  let platform := System.Platform.target
  let runner := platform.startsWith "x86_64" && platform.contains "linux"
  unless runner do logInfo "Leaving out arm64-run, which currently builds on x86-64 Linux hosts."
  let packages := ["@arm64", "@arm64-user", "@arm64-demo"] ++ if runner then ["@arm64-run"] else []
  let specs := parseTargetSpecs (← getWorkspace) packages
  buildSpecs (← specs.toIO (IO.userError ·.toString))
