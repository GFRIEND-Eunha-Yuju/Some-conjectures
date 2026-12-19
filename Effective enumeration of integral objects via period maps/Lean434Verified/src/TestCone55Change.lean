import TestCone55Atlas

/-! # Independence from the chosen rational three-form

Compare different choices through the principal divisor of their ratio.
The pullback used here is the original Q-Cartier pullback, not a new one.
-/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial Seven53
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 5500

variable (X : ComplexVariety)

theorem form_ratio (p : X.scheme ⟶ Sp D) [IsIso p] (hn : X.IsNormal) (e : p ≫ πX = X.structural)
    (ω : RationalTopForms X 3) (hω : ω ≠ 0) :
    ∃ u : X.scheme.functionFieldˣ, ω = (u : X.scheme.functionField) • topWedge X (coords X p) := by
  obtain ⟨E⟩ := base_prime X p
  let R := X.scheme.presheaf.stalk E.1
  let F := X.scheme.functionField
  have ha : algebraMap ℂ (X.scheme.presheaf.stalk E.1) = (p ≫ πX).spOs E.1 := by
    rw [e]; exact scalar_eq _ _
  let : Algebra ℂ (X.scheme.Os E.1) := X.stalkComplexAlgebra E.1
  obtain ⟨b,_⟩ := kahler_order p (iso_birat X p) (normal_model hn) E.1 E.2 ha
  let b₀ : Module.Basis (Fin 3) R Ω[R⁄ℂ] := b
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) R⁰
  have bc : IsBaseChange F (KaehlerDifferential.map ℂ ℂ R F) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale ℂ R F
  obtain ⟨a,ha'⟩ := wedge_span (bc.basis b₀) ω
  obtain ⟨c,hc⟩ := wedge_span (bc.basis b₀) (topWedge X (coords X p))
  have ha0 : a ≠ 0 := by intro hz; exact hω (ha'.trans (by rw [hz,zero_smul]))
  have hc0 : c ≠ 0 := by intro hz; exact base_form_ne X p hn e (hc.trans (by rw [hz,zero_smul]))
  refine ⟨Units.mk0 (a/c) (div_ne_zero ha0 hc0),?_⟩
  rw [ha',hc,smul_smul,Units.val_mk0,div_mul_cancel₀ _ hc0]

section Change
variable {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    (hK : IsDivisorOfForm X d ω K) (u : X.scheme.functionFieldˣ)

include hK in
lemma change_form : IsDivisorOfForm X d ((u : X.scheme.functionField) • ω)
    (K + principalDivisor X.scheme u) := by
  refine ⟨smul_ne_zero u.ne_zero hK.1,fun E v ↦ ?_⟩
  have h := hK.2 E (v * u)
  rw [Units.val_mul, X.scheme.ord_mul v.ne_zero u.ne_zero] at h
  rw [smul_smul,h,Finsupp.add_apply,principalDivisor_apply]
  omega

lemma shift_rationalize (K : WeilDivisor X.scheme) :
    rationalize X.scheme (K + principalDivisor X.scheme u) + 0 =
      (rationalize X.scheme K + 0) + rationalPrincipalDivisor X.scheme u := by
  rw [add_zero,add_zero]
  ext E
  change ((K E + (principalDivisor X.scheme u) E : ℤ) : ℚ) = (K E : ℚ) + _
  rw [Int.cast_add]; rfl

lemma change_qcartier (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)) :
    IsQCartier X.scheme (rationalize X.scheme (K + principalDivisor X.scheme u) + 0) := by
  rw [shift_rationalize]
  exact isQCartier_add hQ (isQCartier_principal _ _)

variable (Y : BirationalModel X)

lemma pull_smul (ω : RationalTopForms X d) :
    fieldPullback Y.fieldEquiv d ((u : X.scheme.functionField) • ω) =
      (functionFieldPullback Y.morphism (u : X.scheme.functionField)) • fieldPullback Y.fieldEquiv d ω := by
  let : Algebra X.scheme.functionField Y.variety.scheme.functionField := Y.fieldEquiv.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower ℂ X.scheme.functionField Y.variety.scheme.functionField :=
    IsScalarTower.of_algebraMap_eq' (by ext z; exact (Y.fieldEquiv.commutes z).symm)
  unfold fieldPullback
  rw [map_smul, ← IsScalarTower.algebraMap_smul Y.variety.scheme.functionField, ← Y.induced]
  rfl

lemma change_model (hn : X.IsNormal) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    {KY : WeilDivisor Y.variety.scheme} (hy : IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY) :
    ∃ KY' : WeilDivisor Y.variety.scheme,
      IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ((u : X.scheme.functionField) • ω)) KY' ∧
      ∀ E : PrimeDivisor Y.variety.scheme, (KY' E : ℚ) - pullbackQCartier hn Y.morphism
          (rationalize X.scheme (K + principalDivisor X.scheme u) + 0) (change_qcartier X u hQ) E =
        (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E := by
  let v := Units.map (functionFieldPullback Y.morphism).toMonoidHom u
  refine ⟨KY + principalDivisor Y.variety.scheme v,?_,fun E ↦ ?_⟩
  · rw [pull_smul]
    exact change_form Y.variety hy v
  · generalize change_qcartier X u hQ = h
    revert h
    rw [shift_rationalize]
    intro h
    rw [pullbackQCartier_add hn _ hQ (isQCartier_principal _ u),pullbackQCartier_principal,
      Finsupp.add_apply,Finsupp.add_apply,Int.cast_add]
    change (KY E : ℚ) + (principalDivisor Y.variety.scheme v E : ℚ) -
      (pullbackQCartier hn Y.morphism _ hQ E + (principalDivisor Y.variety.scheme v E : ℚ)) = _
    ring
end Change
