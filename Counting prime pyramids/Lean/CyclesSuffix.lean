import Mathlib

namespace Q404

noncomputable def suffix (n h : ℕ) (i j : Fin (n-h)) : ℝ :=
  if Nat.Prime (2*(h+i.val)+2*(h+j.val)+3) then 1 else 0

end Q404
