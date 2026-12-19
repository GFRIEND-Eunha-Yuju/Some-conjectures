import VolumeMul

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

noncomputable section

def detSign (j : ℕ) : Poly := [([], [((if j % 2 = 0 then 1 else -1), 1)])]

def detBranch (x : Poly × List (List Poly)) : List (Poly × List (List Poly)) :=
  (List.range x.2.length).map fun j =>
    (polyMul x.1 (polyMul (detSign j) ((x.2[0]?.getD [])[j]?.getD [])),
      x.2.tail.map (fun row => row.eraseIdx j))

def detExpand (xs : List (Poly × List (List Poly))) := xs.flatMap detBranch

def detCode (d : ℕ) (a : List (List Poly)) : Poly :=
  ((detExpand^[d]) [(detSign 0, a)]).flatMap Prod.fst

end

end Q478.External
