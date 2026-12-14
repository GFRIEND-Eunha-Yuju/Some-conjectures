import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A presentation of the split torus with both signs of every coordinate,
including the time coordinate. -/

namespace Q474.Geometry

open AddMonoidAlgebra
noncomputable section

variable {K α : Type*} [Field K] [Fintype α]

def torusPresentation (K α : Type*) [Field K] [Fintype α] :
    MvPolynomial (Bool × α) K →+* AddMonoidAlgebra K (α → ℤ) :=
  MvPolynomial.eval₂Hom singleZeroRingHom fun
  | (true, i) => single (Pi.basisFun ℤ α i) 1
  | (false, i) => single (-(Pi.basisFun ℤ α i)) 1

def torusRelation (K : Type*) [Field K] (i : α) : MvPolynomial (Bool × α) K :=
  MvPolynomial.X (true, i) * MvPolynomial.X (false, i) - 1

theorem torusPresentation_C (c : K) :
    torusPresentation K α (MvPolynomial.C c) = single 0 c :=
  MvPolynomial.eval₂Hom_C _ _ c

theorem torusPresentation_pos (i : α) :
    torusPresentation K α (MvPolynomial.X (true, i)) = single (Pi.basisFun ℤ α i) 1 := by
  rw [torusPresentation, MvPolynomial.eval₂Hom_X']

theorem torusPresentation_neg (i : α) :
    torusPresentation K α (MvPolynomial.X (false, i)) = single (-(Pi.basisFun ℤ α i)) 1 := by
  rw [torusPresentation, MvPolynomial.eval₂Hom_X']

def torusPower (K : Type*) [Field K] (i : α) : ℤ → MvPolynomial (Bool × α) K
  | .ofNat n => MvPolynomial.X (true, i) ^ n
  | .negSucc n => MvPolynomial.X (false, i) ^ (n+1)

theorem torusPower_value (i : α) (z : ℤ) :
    torusPresentation K α (torusPower K i z) = single (z • Pi.basisFun ℤ α i) 1 := by
  cases z with
  | ofNat n =>
    rw [torusPower, map_pow, torusPresentation_pos, single_pow, one_pow]
    simp
  | negSucc n =>
    rw [torusPower, map_pow, torusPresentation_neg, single_pow, one_pow]
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, neg_smul, natCast_zsmul,
      smul_neg]

def torusWord (K : Type*) [Field K] (u : α → ℤ) : MvPolynomial (Bool × α) K :=
  ∏ i, torusPower K i (u i)

theorem torusWord_value (u : α → ℤ) :
    torusPresentation K α (torusWord K u) = single u 1 := by
  classical
  have h (s : Finset α) : torusPresentation K α (∏ i ∈ s, torusPower K i (u i)) =
      single (∑ i ∈ s, u i • Pi.basisFun ℤ α i) 1 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, map_one, one_def]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, map_mul, ih, torusPower_value,
        single_mul_single, one_mul]
  have hu : ∑ i, u i • Pi.basisFun ℤ α i = u := by
    simpa using (Pi.basisFun ℤ α).sum_repr u
  rw [torusWord, h, hu]

def torusPolynomial (p : AddMonoidAlgebra K (α → ℤ)) : MvPolynomial (Bool × α) K :=
  ∑ u ∈ p.coeff.support, MvPolynomial.C (p.coeff u) * torusWord K u

theorem torusPresentation_polynomial (p : AddMonoidAlgebra K (α → ℤ)) :
    torusPresentation K α (torusPolynomial p) = p := by
  rw [torusPolynomial, map_sum]
  simp only [map_mul, torusPresentation_C, torusWord_value, single_mul_single,
    zero_add, mul_one]
  exact sum_coeff_single p

theorem torusPresentation_surjective (K α : Type*) [Field K] [Fintype α] :
    Function.Surjective (torusPresentation K α) :=
  fun p => ⟨torusPolynomial p, torusPresentation_polynomial p⟩

private abbrev relationIdeal (K α : Type*) [Field K] :=
  Ideal.span (Set.range (torusRelation (α := α) K))

private def pairUnit (K : Type*) [Field K] (i : α) :
    (MvPolynomial (Bool × α) K ⧸ relationIdeal K α)ˣ :=
  let q := Ideal.Quotient.mk (relationIdeal K α)
  let h : q (MvPolynomial.X (true, i)) * q (MvPolynomial.X (false, i)) = 1 := by
    have h0 : q (torusRelation K i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [torusRelation, map_sub, map_mul, map_one] at h0
    exact sub_eq_zero.mp h0
  ⟨_, _, h, (mul_comm _ _).trans h⟩

private def pairCharacter (K α : Type*) [Field K] [Fintype α] :
    Multiplicative (α → ℤ) →* (MvPolynomial (Bool × α) K ⧸ relationIdeal K α)ˣ where
  toFun u := ∏ i, pairUnit K i ^ u.toAdd i
  map_one' := by simp
  map_mul' u v := by
    change (∏ i, pairUnit K i ^ (u.toAdd i + v.toAdd i)) = _
    simp only [zpow_add, Finset.prod_mul_distrib]

private theorem pairCharacter_basis (i : α) :
    pairCharacter K α (Multiplicative.ofAdd (Pi.basisFun ℤ α i)) = pairUnit K i := by
  classical
  change (∏ j, pairUnit K j ^ Pi.basisFun ℤ α i j) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private def fromTorus (K α : Type*) [Field K] [Fintype α] :
    AddMonoidAlgebra K (α → ℤ) →+* (MvPolynomial (Bool × α) K ⧸ relationIdeal K α) :=
  liftNCRingHom ((Ideal.Quotient.mk (relationIdeal K α)).comp MvPolynomial.C)
    ((Units.coeHom _).comp (pairCharacter K α)) (fun _ _ => mul_comm _ _)

private theorem fromTorus_single (u : α → ℤ) (c : K) :
    fromTorus K α (single u c) =
      Ideal.Quotient.mk (relationIdeal K α) (MvPolynomial.C c) *
        (pairCharacter K α (Multiplicative.ofAdd u)).val := by
  unfold fromTorus
  erw [liftNCRingHom_single]
  rfl

theorem torusPresentation_kernel (K α : Type*) [Field K] [Fintype α] :
    RingHom.ker (torusPresentation K α) =
      Ideal.span (Set.range (torusRelation (α := α) K)) := by
  have he : (fromTorus K α).comp (torusPresentation K α) =
      Ideal.Quotient.mk (relationIdeal K α) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, torusPresentation_C, fromTorus_single,
        show Multiplicative.ofAdd (0 : α → ℤ) = 1 by rfl, map_one, Units.val_one, mul_one]
    · rintro ⟨b, i⟩
      cases b
      · rw [RingHom.comp_apply, torusPresentation_neg, fromTorus_single,
          map_one, map_one, one_mul, show Multiplicative.ofAdd (-Pi.basisFun ℤ α i) =
            (Multiplicative.ofAdd (Pi.basisFun ℤ α i))⁻¹ by rfl, map_inv, pairCharacter_basis]
        rfl
      · rw [RingHom.comp_apply, torusPresentation_pos, fromTorus_single,
          map_one, map_one, one_mul, pairCharacter_basis]
        rfl
  apply le_antisymm
  · intro p hp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := relationIdeal K α)).mp
    rw [← he, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change torusPresentation K α (torusRelation K i) = 0
    rw [torusRelation, map_sub, map_mul, torusPresentation_pos,
      torusPresentation_neg, single_mul_single, add_neg_cancel, one_mul, ← one_def,
      map_one, sub_self]

end
end Q474.Geometry
