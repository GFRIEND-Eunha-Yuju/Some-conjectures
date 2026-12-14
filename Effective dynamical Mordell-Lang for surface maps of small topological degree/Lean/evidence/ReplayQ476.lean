import Lean
import Lean.Replay

open Lean

/-- Replay the complete list of local modules against Mathlib in a single environment.
    Module data is taken from the last part, as in LeanChecker.lean. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [manifest] := args | throw <| IO.userError "supply the module list"
  let targets ← IO.FS.lines manifest
  if targets.isEmpty then throw <| IO.userError "empty module list"
  Lean.withImportModules #[{module := `Mathlib}] {} fun env => do
    let mut newConstants : Std.HashMap Name ConstantInfo := {}
    for target in targets do
      let mFile ← findOLean target.toName
      let mut fnames := #[mFile]
      let sFile := OLeanLevel.server.adjustFileName mFile
      if ← sFile.pathExists then
        fnames := fnames.push sFile
        let pFile := OLeanLevel.private.adjustFileName mFile
        if ← pFile.pathExists then fnames := fnames.push pFile
      let parts ← readModuleDataParts fnames
      let some (md, _) := parts.back? | throw <| IO.userError s!"empty {target}"
      for name in md.constNames, ci in md.constants do
        if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {name}"
        if let some old := newConstants[name]? then
          unless old == ci do throw <| IO.userError s!"conflict {name}"
        newConstants := newConstants.insert name ci
      IO.println s!"loaded {target} {md.constNames.size}"
    discard <| env.toKernelEnv.replay newConstants
    IO.println s!"REPLAY OK {targets.size} modules {newConstants.size} constants"
