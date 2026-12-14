import Q472.Arithmetic.Enumerate

/-!
The leading coefficient of a monic polynomial is implicit in the length
of the list of lower coefficients. Searching these lists requires only
Horner evaluation and equality in the field.
-/

namespace Q472.Arithmetic.MonicList

open Polynomial Enumerate

theorem split_top (k : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ k) :
    ∃ l : List ℤ, l.length = k ∧ X ^ k * C (p.coeff k) + polynomial l = p := by
  induction k generalizing p with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simpa [polynomial] using
      (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)).symm
  | succ k ih =>
    have hd : p.divX.natDegree ≤ k := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega
    obtain ⟨l, hl, he⟩ := ih p.divX hd
    rw [Polynomial.coeff_divX] at he
    refine ⟨p.coeff 0 :: l, by simp [hl], ?_⟩
    rw [polynomial, pow_succ', mul_assoc, ← add_assoc, ← mul_add, he, X_mul_divX_add]

theorem degree_lt_length (l : List ℤ) :
    (polynomial l).degree < (l.length : WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  induction l with
  | nil => simp [polynomial]
  | cons a l ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      have h : l.length ≤ k := Nat.le_of_succ_le_succ hk
      rw [polynomial, coeff_add, coeff_X_mul, coeff_C, ih k h]
      simp

theorem integral_iff {K : Type*} [Field K] (x : K) :
    IsIntegral ℤ x ↔ ∃ l : List ℤ, x ^ l.length + Enumerate.horner x l = 0 := by
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨l, hl, he⟩ := split_top p.natDegree p le_rfl
    have hlead : p.coeff p.natDegree = 1 := hp
    rw [hlead, map_one, mul_one, ← hl] at he
    change p.eval₂ (Int.castRingHom K) x = 0 at hx
    rw [← he] at hx
    exact ⟨l, by simpa [Enumerate.eval_eq] using hx⟩
  · rintro ⟨l, he⟩
    refine ⟨X ^ l.length + polynomial l, monic_X_pow_add (degree_lt_length l), ?_⟩
    change (X ^ l.length + polynomial l).eval₂ (Int.castRingHom K) x = 0
    simpa [Enumerate.eval_eq] using he

end Q472.Arithmetic.MonicList
