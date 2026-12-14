import Q474.Decision.ResidueState
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.Minpoly.Field

/-! Correctness of the zero test for rational coordinates in the power basis. -/
namespace Q474.Decision.FieldCode

open Polynomial

/-- Coefficients run from the constant term upwards. Trailing zeros are allowed. -/
noncomputable def coordinatePoly : List ℚ → ℚ[X]
  | [] => 0
  | c :: l => C c + X * coordinatePoly l

theorem coordinatePoly_natDegree (c : ℚ) (l : List ℚ) :
    (coordinatePoly (c :: l)).natDegree ≤ l.length := by
  induction l generalizing c with
  | nil => simp [coordinatePoly]
  | cons d l ih =>
    rw [coordinatePoly]
    apply natDegree_add_le_of_degree_le
    · simp
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X, List.length_cons, Nat.add_comm]
      exact Nat.succ_le_succ (ih d)

theorem coordinatePoly_zero_coeffs (l : List ℚ) (hz : coordinatePoly l = 0) :
    ∀ c ∈ l, c = 0 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [coordinatePoly] at hz
    have hd : d = 0 := by
      simpa using congrArg (Polynomial.eval (0 : ℚ)) hz
    rw [hd, map_zero, zero_add] at hz
    have hl := ih ((mul_eq_zero.mp hz).resolve_left X_ne_zero)
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · exact h.trans hd
    · exact hl c h

variable {K : Type*} [Field K] [CharZero K]

theorem aeval_coordinatePoly (a : K) (l : List ℚ) :
    aeval a (coordinatePoly l) = Q474.Decision.horner a (l.map (fun c : ℚ => (c : K))) := by
  induction l with
  | nil => simp [coordinatePoly, Q474.Decision.horner]
  | cons c l ih =>
    rw [coordinatePoly, map_add, map_mul, aeval_C, aeval_X, ih]
    rfl

/-- A list shorter than or equal to the degree of the minimal polynomial
cannot encode zero unless all its entries vanish. -/
theorem horner_zero_coeffs (a : K) (l : List ℚ)
    (hlen : l.length ≤ (minpoly ℚ a).natDegree)
    (hz : Q474.Decision.horner a (l.map (fun c : ℚ => (c : K))) = 0) :
    ∀ c ∈ l, c = 0 := by
  rw [← aeval_coordinatePoly] at hz
  apply coordinatePoly_zero_coeffs
  by_contra hn
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ a hz) hn
  cases l with
  | nil => exact hn rfl
  | cons c l =>
    exact Nat.not_succ_le_self l.length
      (hlen.trans (hle.trans (coordinatePoly_natDegree c l)))

/-- Extract exactly the first n coordinates, including zero coefficients. -/
def coefficientBlock : ℕ → (ℕ → ℚ) → List ℚ
  | 0, _ => []
  | n + 1, f => f 0 :: coefficientBlock n (fun i => f (i + 1))

theorem coefficientBlock_length (n : ℕ) (f : ℕ → ℚ) :
    (coefficientBlock n f).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [coefficientBlock, List.length_cons, ih]

theorem coeff_coordinatePoly_block (n : ℕ) (f : ℕ → ℚ)
    (hf : ∀ j, n ≤ j → f j = 0) (i : ℕ) :
    (coordinatePoly (coefficientBlock n f)).coeff i = f i := by
  induction n generalizing f i with
  | zero => simp [coefficientBlock, coordinatePoly, hf i (Nat.zero_le i)]
  | succ n ih =>
    rw [coefficientBlock, coordinatePoly, coeff_add]
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_add, coeff_X_mul]
      exact ih (fun j => f (j + 1)) (fun j hj => hf (j + 1) (Nat.succ_le_succ hj)) i

theorem coordinatePoly_block (n : ℕ) (p : ℚ[X])
    (hp : ∀ j, n ≤ j → p.coeff j = 0) :
    coordinatePoly (coefficientBlock n p.coeff) = p :=
  Polynomial.ext (coeff_coordinatePoly_block n p.coeff hp)

/-- The leading power of an integral element is an explicit combination of
the preceding powers, using the negative lower coefficients of its minimal polynomial. -/
theorem exists_horner_relation (a : K) (ha : IsIntegral ℚ a) :
    ∃ l : List ℚ, l.length = (minpoly ℚ a).natDegree ∧
      a ^ l.length = Q474.Decision.horner a (l.map (fun c : ℚ => (c : K))) := by
  let p : ℚ[X] := X ^ (minpoly ℚ a).natDegree - minpoly ℚ a
  have hp : ∀ j, (minpoly ℚ a).natDegree ≤ j → p.coeff j = 0 := by
    intro j hj
    unfold p
    rw [coeff_sub, coeff_X_pow]
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [ite_eq_right (Nat.ne_of_gt hlt), coeff_eq_zero_of_natDegree_lt hlt, sub_zero]
    · rw [← heq, ite_eq_left rfl]
      change 1 - (minpoly ℚ a).leadingCoeff = 0
      rw [show (minpoly ℚ a).leadingCoeff = 1 from minpoly.monic ha, sub_self]
  refine ⟨coefficientBlock (minpoly ℚ a).natDegree p.coeff, coefficientBlock_length _ _, ?_⟩
  rw [coefficientBlock_length, ← aeval_coordinatePoly, coordinatePoly_block _ p hp]
  unfold p
  rw [map_sub, map_pow, aeval_X, minpoly.aeval, sub_zero]

end Q474.Decision.FieldCode
