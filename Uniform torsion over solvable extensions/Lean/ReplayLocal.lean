import Lean
import Lean.Replay

open Lean

/-- Check all constants of the local modules against the imported Mathlib
environment. The module list comes from a fresh Q473 build. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.length != 522 then throw <| IO.userError "expected 522 modules"
  Lean.withImportModules #[{module := `Mathlib}] {} fun env => do
    let mut decls := {}
    let mut count := 0
    for arg in args do
      let mod := arg.toName
      unless (`Q473).isPrefixOf mod do throw <| IO.userError "unexpected module"
      let file ← findOLean mod
      let mut files := #[file]
      for level in [OLeanLevel.server, OLeanLevel.private] do
        let f := level.adjustFileName file
        if ← f.pathExists then files := files.push f
      let parts ← readModuleDataParts files
      if h : parts.size = 0 then throw <| IO.userError "no module data" else
        let ds := parts[parts.size-1].1
        IO.println s!"READ {arg} {ds.constants.size}"
        for name in ds.constNames, ci in ds.constants do
          decls := decls.insert name ci
          count := count + 1
    IO.println s!"READ_CONSTANTS {count}"
    if count == 0 then throw <| IO.userError "empty collection"
    let verified ← env.toKernelEnv.replay decls
    let mut safe := 0
    for (name, info) in decls do
      if info.isUnsafe || info.isPartial then
        IO.println s!"SKIP_UNSAFE_OR_PARTIAL {name}"
      else
        if (verified.find? name).isNone then throw <| IO.userError s!"missing {name}"
        if (env.find? name).isSome then throw <| IO.userError s!"already imported {name}"
        match info with
        | .axiomInfo _ => throw <| IO.userError s!"new axiom {name}"
        | _ => pure ()
        safe := safe + 1
    IO.println s!"SAFE_CONSTANTS {safe}"
    IO.println "KERNEL_REPLAY_OK"

