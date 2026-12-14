import Q476.CurveCanonicalAssembly
import Q476.CurvePlaceProjection
import Q476.CurveGenusZeroRR

/-!
# Affine coordinates for automorphisms in genus zero

The class of a divisor consisting of one place is invariant. Multiplying
the pullback by a function with the required divisor gives a linear map
on the space of sections. Its two-step invariant flag supplies the affine
coordinate, including when the action has a repeated eigenvalue.
-/

namespace Q476.CurveGenusZeroAut

open AlgebraicCurve AlgebraicCurve.SemilinearAut
open scoped IntermediateField

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- In genus zero the same lower bound supplies a section for the
degree-zero difference and at least two sections for a point. -/
theorem sections_lower_bound (hg : genusFF K F = 0) (D : Divisor K F) :
    Divisor.degree D + 1 ≤ (ell D : ℤ) := by
  obtain ⟨W, rr⟩ := CurveCanonicalAssembly.exists_canonical K F
  have equality := rr D
  rw [hg] at equality
  omega

theorem finite_affine_of_genus_zero (σ : F ≃ₐ[K] F) (hg : genusFF K F = 0) :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧
      ∃ a b : K, a ≠ 0 ∧ σ t = algebraMap K F a * t + algebraMap K F b := by
  classical
  obtain ⟨x, hx, hfin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have : FiniteDimensional K⟮x⟯ F := hfin
  have places : Nonempty (Place K F) := by
    by_contra empty
    have rank := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
      x hx (0 : Divisor K F) (fun v => (empty ⟨v⟩).elim)
    rw [map_zero] at rank
    have positive : 0 < Module.finrank K⟮x⟯ F := Module.finrank_pos
    omega
  obtain ⟨P⟩ := places
  let D : Divisor K F := Finsupp.single P 1
  have degree : Divisor.degree D = 1 := by
    unfold D
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed P]
    norm_num
  have dim : 2 ≤ ell D := by
    have bound := sections_lower_bound hg D
    rw [degree] at bound
    omega
  have hasSection : 0 < ell (D - ofAlgAut σ • D) := by
    have bound := sections_lower_bound hg (D - ofAlgAut σ • D)
    rw [map_sub, CurvePullback.degree_eq σ D, sub_self] at bound
    omega
  have principal := CurveCanonical.isPrincipal_sub_of_section
    (CurvePullback.degree_eq σ D) hasSection
  obtain ⟨h, hne, stable⟩ := CurvePullback.exists_stable σ D principal
  have : FiniteDimensional K (LSpace D) :=
    Module.finite_of_finrank_pos (show 0 < ell D by omega)
  obtain ⟨t, ht, law⟩ :=
    CurveInvariant.exists_affine_coordinate σ (LSpace D) dim h hne stable
  exact ⟨t, ht, finiteDimensional_adjoin_of_transcendental x ht, law⟩

/-- One interface for genus zero and genus at least two. -/
theorem finite_affine_of_genus_ne_one (σ : F ≃ₐ[K] F) (hg : genusFF K F ≠ 1) :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧
      ∃ a b : K, a ≠ 0 ∧ σ t = algebraMap K F a * t + algebraMap K F b := by
  by_cases zero : genusFF K F = 0
  · exact finite_affine_of_genus_zero σ zero
  · exact CurveCanonicalAssembly.finite_affine_of_genus_ge_two σ (by omega)

/-- The corresponding map on places has finite fibers, including at infinity. -/
theorem affine_projection (σ : F ≃ₐ[K] F) (hg : genusFF K F ≠ 1) :
    ∃ (t : F) (a b : K), a ≠ 0 ∧ Transcendental K t ∧
      (∀ z : Option K, Set.Finite {v : Place K F | CurvePlaceProjection.eval t v = z}) ∧
      Function.Semiconj (CurvePlaceProjection.eval t)
        (fun v : Place K F => (ofAlgAut σ)⁻¹ • v)
        (Option.map fun x => a * x + b) := by
  obtain ⟨t, ht, _, a, b, ha, law⟩ := finite_affine_of_genus_ne_one σ hg
  exact ⟨t, a, b, ha, ht, CurvePlaceProjection.finite_fiber ht,
    CurvePlaceProjection.semiconj σ ha law⟩

end Q476.CurveGenusZeroAut
