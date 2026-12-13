import Mathlib
namespace Guy
noncomputable def deg {n : ℕ} (i : Fin n) : ℕ := (Finset.univ.filter (fun j : Fin n => Nat.Prime (i.val + j.val + 2))).card
noncomputable def D (n : ℕ) : ℝ := (∑ i : Fin n, (deg i : ℝ)) / n
end Guy
