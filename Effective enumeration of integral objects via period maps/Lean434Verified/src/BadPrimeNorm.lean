import HermiteCommon

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

theorem bad_nat_norm (p : Nat.Primes) (n : ℕ) (hn : n < p.val) :
    ‖(n : Qpbar p)⁻¹‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [h]
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p.val] (Qpbar p)), norm_algebraMap']
  apply inv_le_one_of_one_le₀
  exact le_of_not_gt fun hlt =>
    hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Padic.norm_natCast_lt_one_iff.mp hlt))

#print axioms bad_nat_norm

end Q478.External
