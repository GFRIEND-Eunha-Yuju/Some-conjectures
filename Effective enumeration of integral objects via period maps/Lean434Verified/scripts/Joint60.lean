import LeanChecker

/- Joint60: cut41 followed by the prospectively hashed extension and two final OAI dependencies with a resolution trace and fail-closed equality checks. No project
   module is imported into the starting kernel. There is one evolving kernel. -/
open Lean
set_option maxHeartbeats 0
unsafe def jointReplay (input : System.FilePath) : IO Unit := do
  let mut names : Array Name := (← IO.FS.lines input).map String.toName
  let mut wanted := Std.HashSet.ofArray names
  unless wanted.size == names.size && names.size > 0 do throw <| IO.userError "bad module list"
  let filesOut ← IO.FS.Handle.mk "resolved.tsv" .write
  let edges ← IO.FS.Handle.mk "imports.tsv" .write
  let decls ← IO.FS.Handle.mk "names.tsv" .write
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut data : Std.HashMap Name ModuleData := {}
  for m in names do
    let file ← findOLean m
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let part := level.adjustFileName file
      if ← part.pathExists then files := files.push part
    for part in files do filesOut.putStrLn s!"project\t{m}\t{part}"
    let parts ← readModuleDataParts files
    let some (md, _) := parts.back? | throw <| IO.userError s!"empty object {m}"
    unless md.constNames.size == md.constants.size do throw <| IO.userError s!"bad size {m}"
    data := data.insert m md
    for imp in md.imports do
      edges.putStrLn s!"{m}\t{imp.module}"
      if !wanted.contains imp.module && !seen.contains imp.module then
        seen := seen.insert imp.module
        deps := deps.push {module := imp.module}
  edges.flush
  for line in ← IO.FS.lines "preload.txt" do
    let m := line.toName
    unless seen.contains m do
      if wanted.contains m then throw <| IO.userError s!"project named in preload {m}"
      seen := seen.insert m
      deps := deps.push {module := m}
  let (_, s) ← importModulesCore deps |>.run
  let ext ← finalizeImport s deps {} 0 false false (isModule := true)
  for m in ext.header.moduleNames do
    if wanted.contains m then throw <| IO.userError s!"project import leaked into base {m}"
    let file ← findOLean m
    filesOut.putStrLn s!"external\t{m}\t{file}"
  filesOut.flush
  let mut kernel := ext.toKernelEnv
  let mut done : NameSet := {}
  let mut count := 0
  let mut total := 0
  let mut duplicates := 0
  let mut skipped := 0
  let out ← IO.getStdout
  IO.println s!"external modules {ext.header.moduleNames.size}, project modules {names.size}"
  out.flush
  for phase in [0:2] do
    if phase == 1 then
      IO.println s!"BASE_PASS {count} {total}"
      out.flush
      decls.flush
      let fileList : System.FilePath := "extension.txt"
      let mut waited := 0
      while !(← fileList.pathExists) do
        if waited > 10800 then throw <| IO.userError "missing extension"
        IO.sleep 1000
        waited := waited + 1
      let extra := (← IO.FS.lines fileList).map String.toName
      unless extra.size > 0 do throw <| IO.userError "empty extension"
      let known := Std.HashSet.ofArray ext.header.moduleNames
      for m in extra do
        if wanted.contains m || known.contains m then throw <| IO.userError s!"duplicate module: {m}"
        wanted := wanted.insert m
        names := names.push m
      for m in extra do
        let file ← findOLean m
        let mut files := #[file]
        for level in [OLeanLevel.server, OLeanLevel.private] do
          let part := level.adjustFileName file
          if ← part.pathExists then files := files.push part
        for part in files do filesOut.putStrLn s!"project\t{m}\t{part}"
        let parts ← readModuleDataParts files
        let some (md, _) := parts.back? | throw <| IO.userError s!"empty object {m}"
        unless md.constNames.size == md.constants.size do throw <| IO.userError s!"bad size {m}"
        data := data.insert m md
        for imp in md.imports do
          unless wanted.contains imp.module || known.contains imp.module do
            throw <| IO.userError s!"unbound import {m} {imp.module}"
          edges.putStrLn s!"{m}\t{imp.module}"
      filesOut.flush
      edges.flush
    while count < names.size do
      let before := count
      for m in names do
        if done.contains m then continue
        let some md := data[m]? | throw <| IO.userError s!"no data for {m}"
        if md.imports.any (fun d => wanted.contains d.module && !done.contains d.module) then continue
        let mut cs : Std.HashMap Name ConstantInfo := {}
        for n in md.constNames, c in md.constants do
          if n != c.name || cs.contains n then throw <| IO.userError s!"duplicate or wrong name {m} {n}"
          decls.putStrLn s!"{m}\t{n}"
          if c.isUnsafe || c.isPartial then
            IO.println s!"SKIP\t{m}\t{n}"
            skipped := skipped + 1
          if let some old := kernel.find? n then
            let origin := if (ext.find? n).isSome then "external" else "project"
            IO.println s!"OVERLAP\t{m}\t{n}\t{origin}\t{old.type == c.type}\t{old.value? == c.value?}"
            unless old.type == c.type && old.value? true == c.value? true && old.levelParams == c.levelParams && old.isUnsafe == c.isUnsafe && old.isPartial == c.isPartial do
              throw <| IO.userError s!"conflicting declaration {m} {n}"
            duplicates := duplicates + 1
          cs := cs.insert n c
        unless cs.size == md.constNames.size do throw <| IO.userError s!"bad count {m}"
        kernel ← kernel.replay cs
        done := done.insert m
        count := count + 1
        total := total + cs.size
        IO.println s!"PASS\t{m}\t{cs.size}"
        if count % 10 == 0 then out.flush
      if before == count then throw <| IO.userError "cyclic project imports"
  decls.flush
  IO.println s!"DONE modules={count} declarations={total} overlapping={duplicates} unsafe_or_partial={skipped}"
#eval jointReplay "modules.txt"
