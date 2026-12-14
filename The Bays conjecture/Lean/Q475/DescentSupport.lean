import Mathlib

/-! A polynomial relation with finite character support, before minimizing that support. -/

namespace Q475

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {A F : Type*} [AddCommGroup A] [Field F] [Algebra ℂ F]

attribute [local instance] Polynomial.algebra

private theorem character_coeff_mem_span (χ : A → F) (hzero : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (L : Submodule ℤ A)
    (a : F) (ha : a ∈ Algebra.adjoin ℂ (χ '' (L : Set A))) :
    C a ∈ Submodule.span ℂ[X] ((fun u => C (χ u)) '' (L : Set A)) := by
  let M : Submonoid F :=
    { carrier := χ '' (L : Set A)
      one_mem' := ⟨0, L.zero_mem, hzero⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u + v, L.add_mem hu hv, hadd u v⟩ }
  have h : a ∈ Submodule.span ℂ (M : Set F) := by
    change a ∈ (Algebra.adjoin ℂ (M : Set F)).toSubmodule at ha
    rwa [Algebra.adjoin_eq_span, M.closure_eq] at ha
  clear ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have e : C (c • x) = (C c) • C x := by
      rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_def,
        coe_mapRingHom, map_C, map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hx

private theorem character_poly_mem_span (χ : A → F) (hzero : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (L : Submodule ℤ A)
    (q : Polynomial (Algebra.adjoin ℂ (χ '' (L : Set A)))) :
    q.map (algebraMap (Algebra.adjoin ℂ (χ '' (L : Set A))) F) ∈
      Submodule.span ℂ[X] ((fun u => C (χ u)) '' (L : Set A)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [map_C]
    exact character_coeff_mem_span χ hzero hadd L a.val a.property
  | add p q hp hq => rw [Polynomial.map_add]; exact Submodule.add_mem _ hp hq
  | monomial n a ih =>
    have h := Submodule.smul_mem _ (X : ℂ[X]) ih
    rw [Algebra.smul_def, Polynomial.algebraMap_def, coe_mapRingHom, map_X] at h
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_X, mul_comm]
    exact h

/-- Clearing denominators and lifting the coefficients to a character span
produces a nonempty relation even when the characters have dependencies. -/
theorem exists_character_polynomial_relation (χ : A → F) (hzero : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (L : Submodule ℤ A) (T : F)
    (hT : IsAlgebraic (IntermediateField.adjoin ℂ (χ '' (L : Set A))) T) :
    ∃ S : Finset A, ∃ p : A → Polynomial ℂ, S.Nonempty ∧
      (∀ u ∈ S, u ∈ L ∧ p u ≠ 0) ∧ ∑ u ∈ S, Polynomial.aeval T (p u) * χ u = 0 := by
  obtain ⟨q, hq, hroot⟩ := hT.restrictScalars (Algebra.adjoin ℂ (χ '' (L : Set A)))
  obtain ⟨p, hp, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ[X]).mp
    (character_poly_mem_span χ hzero hadd L q)
  refine ⟨p.support, p, Finsupp.support_nonempty_iff.mpr ?_, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at he
    have hi : Function.Injective (algebraMap (Algebra.adjoin ℂ (χ '' (L : Set A))) F) :=
      fun _ _ e => Subtype.ext e
    exact (Polynomial.map_ne_zero_iff hi).mpr hq he.symm
  · intro u hu
    exact ⟨(Finsupp.mem_supported ℂ[X] p).mp hp hu, Finsupp.mem_support_iff.mp hu⟩
  · have h := congrArg (Polynomial.eval T) he
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def,
      Polynomial.algebraMap_def, coe_mapRingHom, eval_finsetSum, eval_mul, eval_C,
      eval_map_algebraMap, hroot] at h
    exact h

end Q475
