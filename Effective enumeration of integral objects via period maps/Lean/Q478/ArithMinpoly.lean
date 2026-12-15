import Q478.ArithPrimitive

namespace Q478.Arith

open Polynomial

noncomputable def decodeCoeff (l : List (ℤ × ℕ)) : Polynomial ℚ :=
  l.foldr (fun z p => C ((z.1 : ℚ) / z.2) + X * p) 0

private theorem decodeCoeff_add (l r : List (ℤ × ℕ)) :
    ∃ t, decodeCoeff t = decodeCoeff l + decodeCoeff r := by
  induction l generalizing r with
  | nil => exact ⟨r, by simp [decodeCoeff]⟩
  | cons a l ih =>
    cases r with
    | nil => exact ⟨a :: l, by simp [decodeCoeff]⟩
    | cons b r =>
      obtain ⟨t, ht⟩ := ih r
      let q := (a.1 : ℚ) / a.2 + (b.1 : ℚ) / b.2
      refine ⟨(q.num, q.den) :: t, ?_⟩
      simp only [decodeCoeff, List.foldr_cons] at ht ⊢
      rw [ht, Rat.num_div_den]
      dsimp [q]
      rw [map_add]
      ring

theorem decodeCoeff_surjective : Function.Surjective decodeCoeff := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨l, rfl⟩ := hp
    obtain ⟨r, rfl⟩ := hq
    exact decodeCoeff_add l r
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => exact ⟨[(a.num, a.den)], by simp [decodeCoeff, Rat.num_div_den]⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨(0, 1) :: l, ?_⟩
      simp only [decodeCoeff, List.foldr_cons] at hl ⊢
      rw [hl, pow_succ]
      simp
      <;> ring

theorem exists_representing_coeff (K : Type) [Field K] [NumberField K] :
    ∃ (α : K) (l : List (ℤ × ℕ)), decodeCoeff l = minpoly ℚ α ∧
      IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ ∧
      Algebra.adjoin ℚ ({α} : Set K) = ⊤ := by
  obtain ⟨α, h⟩ := numberField_primitive K
  obtain ⟨l, hl⟩ := decodeCoeff_surjective (minpoly ℚ α)
  refine ⟨α, l, hl, ?_, h⟩
  apply top_unique
  intro x _
  have hx : x ∈ Algebra.adjoin ℚ ({α} : Set K) := by rw [h]; trivial
  have hle : Algebra.adjoin ℚ ({α} : Set K) ≤
      (IntermediateField.adjoin ℚ ({α} : Set K)).toSubalgebra := by
    apply Algebra.adjoin_le
    intro y hy
    exact IntermediateField.subset_adjoin ℚ _ hy
  exact hle hx

end Q478.Arith
