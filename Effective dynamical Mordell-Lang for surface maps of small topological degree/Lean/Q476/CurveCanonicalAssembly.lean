import Q476.CurveCanonical
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
import Q476.CurvePullback
import Q476.CurveInvariant
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental

/-! A function-field automorphism in genus at least two has an affine
semiconjugacy through the ratio of two canonical sections. -/

namespace Q476.CurveCanonicalAssembly

open AlgebraicCurve

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] {D : Divisor K F} {g : ℕ}

/-- One correction factor makes pullback preserve the entire canonical
space. The same factor cancels in the ratio of two sections. -/
theorem exists_affine_coordinate_of_constants (σ : F ≃ₐ[K] F)
    (hC : ConstantsAreBase K F)
    (hRR : ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (g : ℤ)) (hg : 2 ≤ g) :
    ∃ t : F, Transcendental K t ∧ ∃ a b : K, a ≠ 0 ∧
      σ t = algebraMap K F a * t + algebraMap K F b := by
  obtain ⟨hdeg, hell⟩ := CurveCanonical.canonical_data hC hRR
  have hp := CurveCanonical.isPrincipal_sub hRR hdeg
    ((CurvePullback.degree_eq σ D).trans hdeg) ((CurvePullback.ell_eq σ D).trans hell)
  obtain ⟨h, hne, stable⟩ := CurvePullback.exists_stable σ D hp
  have hdim : 2 ≤ ell D := hell.symm ▸ hg
  have : FiniteDimensional K (LSpace D) :=
    Module.finite_of_finrank_pos (show 0 < ell D by omega)
  exact CurveInvariant.exists_affine_coordinate σ (LSpace D) hdim h hne stable

theorem exists_finite_affine_coordinate [Algebra.EssFiniteType K F] (σ : F ≃ₐ[K] F)
    (hRR : ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (g : ℤ)) (hg : 2 ≤ g) :
    ∃ t : F, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F ∧
      ∃ a b : K, a ≠ 0 ∧ σ t = algebraMap K F a * t + algebraMap K F b := by
  obtain ⟨x, hx, hfin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F := hfin
  obtain ⟨t, ht, haf⟩ := exists_affine_coordinate_of_constants σ
    (constantsAreBase_of_isAlgClosed_of_transcendental x hx) hRR hg
  exact ⟨t, ht, finiteDimensional_adjoin_of_transcendental x ht, haf⟩

theorem exists_affine_coordinate [Algebra.EssFiniteType K F] (σ : F ≃ₐ[K] F)
    (hRR : ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (g : ℤ)) (hg : 2 ≤ g) :
    ∃ t : F, Transcendental K t ∧ ∃ a b : K, a ≠ 0 ∧
      σ t = algebraMap K F a * t + algebraMap K F b := by
  obtain ⟨t, ht, _, haf⟩ := exists_finite_affine_coordinate σ hRR hg
  exact ⟨t, ht, haf⟩

open KaehlerDifferential
open scoped IntermediateField

/- The next two proofs adapt the rational function field constructions of
Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental and
Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF.
Nyll adaptation by Naganori Yamaguchi, upstream copyright 2026 Anthropic, PBC.
Apache-2.0. Here the transport and duality arguments are separated, and
the resulting equality is retained for every divisor.
Upstream notices and attribution:
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md
-/

variable [Algebra.EssFiniteType K F]

private theorem canonical_of_tower [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F] :
    ∃ D : Divisor K F, ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (genusFF K F : ℤ) := by
  classical
  have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite _ _
  have : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc K) (nonZeroDivisors (Polynomial K))
  have : Algebra.EssFiniteType K (RatFunc K) :=
    Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)
  have : IsCurveOver K (RatFunc K) := AlgebraicCurve.instIsCurveOverRatFunc K
  have : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  have : ∀ w : Place K F, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : ∀ w : Place K (RatFunc K), w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hRR : FunctionFieldRiemannRoch K F :=
    functionFieldRiemannRoch_of_isAlgClosed_of_isCurveOver
  have hC := constantsAreBase_of_isAlgClosed K F
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) :=
    RationalFunctionField.finiteDimensional_lSpace_zero_of_constantsAreBase K F hC
  have : Nonempty (Place K F) := RationalFunctionField.nonempty_place_of_ratFunc_tower K F
  have hSG := RationalFunctionField.stichtenothGenusExists_of_ratFunc_tower K F
  have hdual : WeilDualityAdelic K F :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists hRR hSG
  have hg : genus K F = genusFF K F := genus_eq_genusFF hRR hdual hC
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  refine ⟨canonicalDivisorOf hω, fun E => ?_⟩
  rw [← hg]
  exact hRR hω E

/-- Riemann–Roch with the same genus as the genus-zero and genus-one branches. -/
theorem exists_canonical (K F : Type*) [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    ∃ D : Divisor K F, ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (genusFF K F : ℤ) := by
  obtain ⟨x, hx, hfin, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  let e := RatFunc.algEquivOfTranscendental x hx
  let : Algebra (RatFunc K) F :=
    ((algebraMap K⟮x⟯ F).comp e.toAlgHom.toRingHom).toAlgebra
  have hsq : RingHom.comp (algebraMap (RatFunc K) F) (e.symm.toRingEquiv : K⟮x⟯ →+* RatFunc K)
      = RingHom.comp (RingEquiv.refl F : F →+* F) (algebraMap K⟮x⟯ F) := by
    refine RingHom.ext fun a => ?_
    change algebraMap K⟮x⟯ F (e (e.symm a)) = algebraMap K⟮x⟯ F a
    rw [e.apply_symm_apply]
  have : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap K F a = algebraMap K⟮x⟯ F (e (algebraMap K (RatFunc K) a))
      rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional (RatFunc K) F :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq
  have : Algebra.IsSeparable (RatFunc K) F :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq
  exact canonical_of_tower (K := K) (F := F)

/-- Every automorphism of a function field of genus at least two over an
algebraically closed field has a finite affine factor. -/
theorem finite_affine_of_genus_ge_two (σ : F ≃ₐ[K] F) (hg : 2 ≤ genusFF K F) :
    ∃ t : F, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F ∧
      ∃ a b : K, a ≠ 0 ∧ σ t = algebraMap K F a * t + algebraMap K F b := by
  obtain ⟨D, hRR⟩ := exists_canonical K F
  exact exists_finite_affine_coordinate σ hRR hg

end Q476.CurveCanonicalAssembly
