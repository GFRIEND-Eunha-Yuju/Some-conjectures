import Mathlib

/-!
# Clearing the rational readout on a sampled integer orbit

For the integral-state test in §§5–6, compute a common denominator and integer
weights. The transition along a progression of step d is the d-th matrix power.
-/

namespace Q472.Univariate.Clear

variable {n : ℕ}

def denominator (w : Fin n → ℚ) : ℕ :=
  ∏ j, (w j).den

def numerator (w : Fin n → ℚ) (i : Fin n) : ℤ :=
  (w i).num * ((∏ j ∈ Finset.univ.erase i, (w j).den : ℕ) : ℤ)

theorem denominator_pos (w : Fin n → ℚ) : 0 < denominator w := by
  unfold denominator
  exact Finset.prod_pos fun j _ => Nat.pos_of_ne_zero (w j).den_nz

theorem clear (w : Fin n → ℚ) (i : Fin n) :
    w i * (denominator w : ℚ) = (numerator w i : ℚ) := by
  have hd : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_nz
  have hnum : w i * ((w i).den : ℚ) = ((w i).num : ℚ) :=
    ((div_eq_iff hd).mp (Rat.num_div_den (w i))).symm
  unfold denominator numerator
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (w j).den) (Finset.mem_univ i),
    Nat.cast_mul, ← mul_assoc, hnum, Int.cast_mul, Int.cast_natCast]

theorem shift (y : ℕ → Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hy : ∀ m, y (m + 1) = A.mulVec (y m)) (m d : ℕ) :
    y (m + d) = (A ^ d).mulVec (y m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    change y (m + (d + 1)) = (A ^ (d + 1)).mulVec (y m)
    rw [← Nat.add_assoc, hy, ih, Matrix.mulVec_mulVec, pow_succ']

theorem sample (y : ℕ → Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hy : ∀ m, y (m + 1) = A.mulVec (y m)) (b d k : ℕ) :
    y (b + d * (k + 1)) = (A ^ d).mulVec (y (b + d * k)) := by
  rw [Nat.mul_succ, ← Nat.add_assoc]
  exact shift y A hy (b + d * k) d

end Q472.Univariate.Clear
