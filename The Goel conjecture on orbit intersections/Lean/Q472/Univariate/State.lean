import Mathlib

/-!
Integer-lattice certificates for the finite-state part of a curve progression.
Here `y` is already sampled on the progression and `A` is the sampled update.
Clearing the weights `w` supplies the positive denominator `D` and coefficients
`c`. With `NeZero D` the state space `Fin n → ZMod D` has a finite enumeration.
-/

namespace Q472.Univariate.State

variable {n : ℕ}

def state (D : ℕ) (y : ℕ → Fin n → ℤ) (m : ℕ) : Fin n → ZMod D :=
  fun i => (y m i : ZMod D)

def step (D : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ZMod D) :
    Fin n → ZMod D :=
  fun i => ∑ j, (A i j : ZMod D) * v j

def num (c : Fin n → ℤ) (y : ℕ → Fin n → ℤ) (m : ℕ) : ℤ :=
  ∑ i, c i * y m i

theorem hstep (D : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (y : ℕ → Fin n → ℤ)
    (hy : ∀ m, y (m + 1) = A.mulVec (y m)) (m : ℕ) :
    state D y (m + 1) = step D A (state D y m) := by
  funext i
  simp only [state, step, hy m, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

theorem hD (D : ℕ) (h : 0 < D) : (D : ℤ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt h

theorem hnum (D : ℕ) (w : Fin n → ℚ) (c : Fin n → ℤ)
    (hw : ∀ i, w i * (D : ℚ) = (c i : ℚ)) (y : ℕ → Fin n → ℤ) (m : ℕ) :
    (∑ i, w i * (y m i : ℚ)) * ((D : ℤ) : ℚ) = (num c y m : ℚ) := by
  simp only [num, Int.cast_natCast, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, hw i]

theorem hmod (D : ℕ) (c : Fin n → ℤ) (y : ℕ → Fin n → ℤ) (i j : ℕ)
    (h : state D y i = state D y j) :
    (D : ℤ) ∣ num c y i - num c y j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simp only [num, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hk : (y i k : ZMod D) = (y j k : ZMod D) := congrFun h k
  rw [hk]

end Q472.Univariate.State
