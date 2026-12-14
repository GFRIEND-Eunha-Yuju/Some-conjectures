import Mathlib

/-!
The opening example. The integer matrix with rows (a,a) and (0,a)
acts on columns by the function below. Both indices start at zero.
-/

namespace Q472.Examples.Meeting

def step (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (a * p.1 + a * p.2, a * p.2)

theorem iterate_step (a x : ℤ) (n : ℕ) :
    (step a)^[n] (x, 1) = ((x + (n : ℤ)) * a ^ n, a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext <;> simp only [step, Nat.cast_succ, pow_succ] <;> ring

theorem common_vector :
    (step 2)^[2] (0, 1) = (8, 4) ∧ (step 4)^[1] (1, 1) = (8, 4) := by
  rw [iterate_step, iterate_step]
  norm_num

theorem meeting_iff (n m : ℕ) :
    (step 2)^[n] (0, 1) = (step 4)^[m] (1, 1) ↔ n = 2 ∧ m = 1 := by
  constructor
  · intro h
    rw [iterate_step, iterate_step, Prod.mk.injEq] at h
    have hpow : StrictMono (fun k : ℕ => (2 : ℤ) ^ k) := by
      apply strictMono_nat_of_lt_succ
      intro k
      change (2 : ℤ) ^ k < 2 ^ (k + 1)
      rw [pow_succ]
      have hp : 0 < (2 : ℤ) ^ k := by positivity
      linarith
    have hn : n = 2 * m := by
      apply hpow.injective
      change (2 : ℤ) ^ n = 2 ^ (2 * m)
      rw [pow_mul, show (2 : ℤ) ^ 2 = 4 by norm_num]
      exact h.2
    have hx := h.1
    rw [h.2] at hx
    have hlin : (0 : ℤ) + n = 1 + (m : ℤ) :=
      mul_right_cancel₀ (by positivity : (4 : ℤ) ^ m ≠ 0) hx
    omega
  · rintro ⟨rfl, rfl⟩
    exact common_vector.1.trans common_vector.2.symm

end Q472.Examples.Meeting
