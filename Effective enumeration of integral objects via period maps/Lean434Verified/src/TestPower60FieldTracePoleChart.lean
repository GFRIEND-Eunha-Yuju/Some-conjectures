import TestPower60FieldTracePole
import TestPrincipal58Regular
import TestWall58Frame
import TestCone55Models

/-! Weighted trace on a finite affine chart. Only the divisor downstairs has
to be reduced; the pullback can be arbitrarily ramified. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Wall58 Q478.Discrepancy56 Q478.TheoremSeven.Cone55 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

variable {X Y : ComplexVariety} (p : Y.scheme ⟶ X.scheme) [IsDominant p]
local notation "K" => X.scheme.functionField
local notation "E" => Y.scheme.functionField

def fieldTrace (t : E) : K :=
  let := (functionFieldPullback p).toAlgebra
  Algebra.trace K E t

lemma tr_eq (t : E) : tr X.structural p t =
    X.structural.spFn ((let := p.mapFn.toAlgebra; (Module.finrank X.scheme.Fn Y.scheme.Fn : ℂ))⁻¹) *
      (show X.scheme.Fn from fieldTrace p t) := by
  unfold fieldTrace
  rw [field_eq p]
  rfl

variable [IsFinite p] (hn : X.IsNormal) (hy : Y.IsNormal)

include hn hy in
/-- An actual section upstairs gives an actual section downstairs after
weighted trace. No assumption that the finite algebra has a chosen basis. -/
theorem affine_power (U : X.scheme.Opens) [Nonempty U] [Nonempty (p ⁻¹ᵁ U)]
    (hu : IsAffineOpen U) {m : ℕ} (hm : 0 < m) (a : K) (t : E)
    (hne : functionFieldPullback p a * t ^ m ≠ 0)
    (ht : ∀ F : PrimeDivisor Y.scheme, p F.1 ∈ U →
      0 ≤ Y.scheme.ord (functionFieldPullback p a * t ^ m) F.1) :
    ∃ r : Γ(X.scheme, U), X.scheme.germToFunctionField U r = a * fieldTrace p t ^ m := by
  obtain ⟨s,hs⟩ := exists_section_of_ord_nonneg Y.scheme hy (p ⁻¹ᵁ U) _ hne
    (fun y h hc => ht ⟨y,hc⟩ h)
  let R := Γ(X.scheme, U)
  let S := Γ(Y.scheme, p ⁻¹ᵁ U)
  let := (functionFieldPullback p).toAlgebra
  have : Module.Finite K E := show (functionFieldPullback p).Finite by
    rw [field_eq]; exact finite_mapFn p
  let := (p.app U).hom.toAlgebra
  let : Algebra R E := ((functionFieldPullback p).comp (X.scheme.germToFunctionField U).hom).toAlgebra
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq' (RingHom.ext
    (functionFieldPullback_germ p U))
  have : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen X.scheme U hu
  have : IsIntegrallyClosed R := integrallyClosed_affine_sections X.scheme hn U hu
  have hsi : _root_.IsIntegral R s := (p.finite_app U hu).to_isIntegral s
  have hi : _root_.IsIntegral R (algebraMap K E a * t ^ m) := by
    change algebraMap S E s = algebraMap K E a * t ^ m at hs
    rw [← hs]
    exact hsi.map (IsScalarTower.toAlgHom R S E)
  exact IsIntegrallyClosed.isIntegral_iff.mp (integral_weighted_trace hm a t hi)

private lemma no_pole {m : ℕ} (hm : 0 < m) {d z : ℤ} (hd : d ≤ 1)
    (h : 0 ≤ ((m-1 : ℕ) : ℤ) * d + (m : ℤ) * z) : 0 ≤ z := by
  by_contra! hz
  have h₁ := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg (m-1))
  have h₂ := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.natCast_nonneg m)
  rw [mul_one] at h₁
  rw [mul_neg_one] at h₂
  omega

include hn hy in
/-- Local form of the reduced-pole trace theorem. The input inequality is
checked at the height-one points upstairs, not on all points of the fibre. -/
theorem fieldTrace_regular (U : X.scheme.Opens) [Nonempty U] [Nonempty (p ⁻¹ᵁ U)]
    (hu : IsAffineOpen U) {m : ℕ} (hm : 0 < m) (d : Kˣ)
    (hd : ∀ P : PrimeDivisor X.scheme, P.1 ∈ U → X.scheme.ord d.val P.1 ≤ 1)
    (t : E) (ht : ∀ F : PrimeDivisor Y.scheme, p F.1 ∈ U →
      0 ≤ ((m-1 : ℕ) : ℤ) * Y.scheme.ord (functionFieldPullback p d.val) F.1 +
        (m : ℤ) * Y.scheme.ord t F.1) :
    ∃ r : Γ(X.scheme, U), X.scheme.germToFunctionField U r = fieldTrace p t := by
  by_cases hz : fieldTrace p t = 0
  · exact ⟨0, by rw [hz, map_zero]⟩
  have ht0 : t ≠ 0 := by
    intro e
    apply hz
    unfold fieldTrace
    rw [e, map_zero]
  have hd' : functionFieldPullback p d.val ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldPullback p).injective).mpr d.ne_zero
  have ne : functionFieldPullback p (d.val ^ (m-1)) * t ^ m ≠ 0 := by
    rw [map_pow]; exact mul_ne_zero (pow_ne_zero _ hd') (pow_ne_zero _ ht0)
  have hj (F : PrimeDivisor Y.scheme) (hf : p F.1 ∈ U) :
      0 ≤ Y.scheme.ord (functionFieldPullback p (d.val ^ (m-1)) * t ^ m) F.1 := by
    rw [map_pow, Y.scheme.ord_mul (pow_ne_zero _ hd') (pow_ne_zero _ ht0),
      ord_pow _ _ hd', ord_pow _ _ ht0]
    exact ht F hf
  obtain ⟨r,hr⟩ := affine_power p hn hy U hu hm _ t ne hj
  have hr0 : r ≠ 0 := by
    intro e
    exact mul_ne_zero (pow_ne_zero (m-1) d.ne_zero) (pow_ne_zero m hz)
      (hr.symm.trans (by rw [e, map_zero]))
  apply exists_section_of_ord_nonneg X.scheme hn U _ hz
  intro x hx hc
  have ho := ord_nonneg_of_section X.scheme U r hr0 x hx
  rw [hr, X.scheme.ord_mul (pow_ne_zero _ d.ne_zero) (pow_ne_zero _ hz),
    ord_pow _ _ d.ne_zero, ord_pow _ _ hz] at ho
  exact no_pole hm (hd ⟨x,hc⟩ hx) ho

omit [IsFinite p] in
lemma tr_of_section {U : X.scheme.Opens} [Nonempty U] {x : X.scheme} (hx : x ∈ U)
    (t : E) (hr : ∃ r : Γ(X.scheme, U), X.scheme.germToFunctionField U r = fieldTrace p t) :
    ∃ u : X.scheme.Os x, X.scheme.toFn x u = tr X.structural p t := by
  obtain ⟨r,hr⟩ := hr
  let := p.mapFn.toAlgebra
  refine ⟨X.structural.spOs x ((Module.finrank X.scheme.Fn Y.scheme.Fn : ℂ)⁻¹) *
    X.scheme.germOs U x hx r, ?_⟩
  rw [map_mul, X.structural.toFn_spOs, tr_eq]
  exact congrArg (X.structural.spFn ((Module.finrank X.scheme.Fn Y.scheme.Fn : ℂ)⁻¹) * ·)
    ((X.scheme.algebraMap_germ_eq_germToFunctionField hx r).trans hr)

#print axioms tr_of_section
#print axioms tr_eq
#print axioms affine_power
#print axioms fieldTrace_regular
end Q478.Power60.FieldTrace
