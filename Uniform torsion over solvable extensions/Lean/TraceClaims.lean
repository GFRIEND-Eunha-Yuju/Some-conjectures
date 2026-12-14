import Q473
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for root in [`Q473.Main.solvable_torsion, `Q473.Main.solvable_torsion_of_jacobian] do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while todo.size > 0 do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let some m := env.getModuleIdxFor? n | continue
      let md := env.header.moduleNames[m.toNat]!
      unless (`Q473).isPrefixOf md do continue
      IO.println s!"USED {root} {md} {n}"
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do todo := todo.push c
    IO.println s!"END {root}"
