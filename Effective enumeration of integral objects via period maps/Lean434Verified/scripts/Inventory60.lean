import LeanChecker
open Lean
set_option maxHeartbeats 0

-- Match LeanChecker.replayFromImports' choice of the most private object part.
-- This process does not import the PM modules; it reads the object files directly.
unsafe def rawInventory : IO Unit := do
  for line in ← IO.FS.lines "all.txt" do
    let m := line.toName
    let file ← findOLean m
    let mut files := #[file]
    let server := OLeanLevel.server.adjustFileName file
    let priv := OLeanLevel.private.adjustFileName file
    if ← server.pathExists then
      files := files.push server
      if ← priv.pathExists then files := files.push priv
    else if ← priv.pathExists then throw <| IO.userError s!"orphan private part: {m}"
    for part in files do IO.println s!"PART\t{m}\t{part}"
    let parts ← readModuleDataParts files
    let some (md, _) := parts.back? | throw <| IO.userError s!"empty module: {m}"
    unless md.constNames.size == md.constants.size do throw <| IO.userError s!"bad length: {m}"
    IO.println s!"COUNT\t{m}\t{md.constNames.size}"
    let some (first, _) := parts[0]? | throw <| IO.userError s!"empty module: {m}"
    unless first.imports == md.imports do throw <| IO.userError s!"different import lists {m}"
    for imp in md.imports do IO.println s!"EDGE\t{m}\t{imp.module}"
    for n in md.constNames, c in md.constants do
      unless n == c.name do throw <| IO.userError s!"wrong name {m} {n}"
      IO.println s!"NAME\t{m}\t{n}\t{isPrivateName n}\t{n.isInternal}\t{c.isUnsafe}\t{c.isPartial}"
  IO.println "INVENTORY_DONE"
#eval rawInventory
