import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials

/-! # Function-field derivations and the generic cotangent stalk -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry KaehlerDifferential

namespace Positive.Active.Deng

/-- The function field is definitionally the generic stalk, but `Scheme.Fn`
is not unfolded by instance search. Use the existing stalk action. -/
noncomputable scoped instance genericCotangentModule {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp ℂ) : Module X.Fn (cotangent π (genericPoint X)) :=
  X.instModuleOsStalk (cotangent π) (genericPoint X)

/-- A complex derivation of the function field is a linear functional on the
actual generic cotangent stalk, with evaluation given by differentiation. -/
theorem exists_generic_derivation_equiv {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp ℂ) [Smooth π] :
    letI := π.spFn.toAlgebra
    ∃ e : Derivation ℂ X.Fn X.Fn ≃ₗ[X.Fn] (cotangent π (genericPoint X) →ₗ[X.Fn] X.Fn),
      ∀ (d : Derivation ℂ X.Fn X.Fn) (a : X.Fn), e d (cotangent.dx π (genericPoint X) a) = d a := by
  let x := genericPoint X
  let := (π.spOs x).toAlgebra
  change ∃ e : Derivation ℂ (X.Os x) (X.Os x) ≃ₗ[X.Os x] (cotangent π x →ₗ[X.Os x] X.Os x),
    ∀ (d : Derivation ℂ (X.Os x) (X.Os x)) (a : X.Os x), e d (cotangent.dx π x a) = d a
  have hconst (c : ℂ) : cotangent.dx π x (π.spOs x c) = 0 := by
    have e := π.comp_spCoord (𝟙 _) c
    rw [Category.comp_id] at e
    rw [π.spOs_apply, e, π.rawMap_apply, cotangent.dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Os x⁄ℂ] →ₗ[X.Os x] cotangent π x,
      ∀ a, u (D ℂ (X.Os x) a) = cotangent.dx π x a :=
    Diff.exists_ofKaehler (B := X.Os x) (A := ℂ) (E := (cotangent.family π).diff.stalk x) hconst
  -- Both bases come from the same smooth coordinates, so their equivalence
  -- is the universal comparison map, including on non-coordinate functions.
  obtain ⟨z, hz⟩ := (π.smoothAt x).exists_chart
  have hc := (Sp.chart_iff.mp hz).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at hc
  change (algebraMap ℂ (X.Os x)).FormalChart z at hc
  let v := hc.basis.equiv (cotangent.basis hz) (Equiv.refl _)
  have hv : v.toLinearMap = u := by
    apply hc.basis.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      cotangent.basis_apply, hc.basis_apply, hu]
  refine ⟨(linearMapEquivDerivation ℂ (X.Os x) (M := X.Os x)).symm.trans v.symm.dualMap, ?_⟩
  intro d a
  have ha : v (D ℂ (X.Os x) a) = cotangent.dx π x a := by
    rw [← LinearEquiv.coe_coe, hv, hu]
  change d.liftKaehlerDifferential (v.symm (cotangent.dx π x a)) = d a
  rw [← ha, v.symm_apply_apply, Derivation.liftKaehlerDifferential_comp_D]

#print axioms exists_generic_derivation_equiv

end Positive.Active.Deng
