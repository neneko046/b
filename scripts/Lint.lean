import CastleNim
import Batteries.Tactic.Lint

/-!
# Project lint driver

Run the default Batteries environment linters, except documentation-presence
checks. Documentation is added where it is useful rather than required for
every declaration.
-/

open Lean Core Batteries.Tactic.Lint

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules #[`CastleNim, `Batteries.Tactic.Lint] {}
    (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {
    fileName := ""
    fileMap := default
  }
  let state : Core.State := { env }
  let (code, _) ← (CoreM.toIO · ctx state) do
    let decls ← getDeclsInPackage `CastleNim
    let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
    let linters := linters.filter fun l =>
      l.name != `docBlame && l.name != `docBlameThm
    let results ← lintCore decls linters (inIO := true)
    let failed := results.any (!·.2.isEmpty)
    let msg ← formatLinterResults results decls
      (groupByFilename := true) "in CastleNim"
      (runSlowLinters := true) .medium linters.size (useErrorFormat := true)
    IO.println (← msg.toString)
    return (if failed then 1 else 0 : UInt32)
  return code
