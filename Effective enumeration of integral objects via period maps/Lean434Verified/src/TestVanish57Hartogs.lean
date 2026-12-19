import TestVanish57Centre
import TestDiscrepancy56Degree

/-! A rational function on a finite étale cover of a modification is regular if
it has no poles above codimension one of the normal base. We first control
all the coefficients of its minimal polynomial, not just its norm. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Set Q478.Discrepancy56 Polynomial
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 500000

variable {X : ComplexVariety} (hX : X.IsNormal) (Y : BirationalModel X)

include hX in
/-- Extend across the missing higher codimension centres *on X*. -/
lemma from_base (a : Y.variety.scheme.functionField)
    (ha : ∀ E : PrimeDivisor Y.variety.scheme, Order.coheight (Y.morphism E.1) = 1 →
      0 ≤ Y.variety.scheme.ord a E.1) :
    ∃ s : Γ(X.scheme, ⊤), functionFieldPullback Y.morphism (X.scheme.germToFunctionField ⊤ s) = a := by
  by_cases h : a = 0
  · exact ⟨0, by rw [map_zero, map_zero, h]⟩
  let b := Y.fieldEquiv.symm a
  have hb : b ≠ 0 := (map_ne_zero_iff _ Y.fieldEquiv.symm.injective).mpr h
  have he : functionFieldPullback Y.morphism b = a := by
    rw [← Y.induced]; exact Y.fieldEquiv.apply_symm_apply _
  have := Y.proper
  have := surjective_of_isDominant_of_isClosed_range Y.morphism Y.morphism.isClosedMap.isClosed_range
  have ho (x : X.scheme) (_ : x ∈ (⊤ : X.scheme.Opens)) (hx : Order.coheight x = 1) :
      0 ≤ X.scheme.ord b x := by
    obtain ⟨y, rfl⟩ := Y.morphism.surjective x
    rw [← ord_centre hX Y y hx b hb, he]
    exact ha ⟨y, (centre hX Y y hx).1⟩ hx
  obtain ⟨s, hs⟩ := exists_section_of_ord_nonneg X.scheme hX ⊤ b hb ho
  exact ⟨s, (congrArg (functionFieldPullback Y.morphism) hs).trans he⟩

section Chart
variable {Z S : Scheme.{0}} [IsIntegral S] [IsIntegral Z] [IsNoetherian Z]
    (p : Z ⟶ S) [IsFinite p] [Etale p]
    (hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))

include hZ in
/-- Avoid the images of the finitely many pole divisors simultaneously. -/
lemma regular_near (a : Z.functionField) (hne : a ≠ 0) (y : S) (hy : Order.coheight y = 1)
    (ha : ∀ F : PrimeDivisor Z, p F.1 = y → 0 ≤ Z.ord a F.1) :
    ∃ U : S.Opens, IsAffineOpen U ∧ y ∈ U ∧
      ∃ _ : Nonempty (p ⁻¹ᵁ U), ∃ v : Γ(Z, p ⁻¹ᵁ U), Z.germToFunctionField (p ⁻¹ᵁ U) v = a := by
  classical
  let B := {F : PrimeDivisor Z | Z.ord a F.1 < 0}
  have hf : B.Finite := (finite_support_ord Z a hne).subset (fun _ h ↦ ne_of_lt h)
  let V : S.Opens := ⟨(⋃ F ∈ B, closure ({p F.1} : Set S))ᶜ,
    (hf.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl⟩
  have hyV : y ∈ V := by
    rintro h
    obtain ⟨F, hF, hcl⟩ := mem_iUnion₂.mp h
    have hle : y ≤ p F.1 := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hcl)
    by_cases h : p F.1 ≤ y
    · exact (not_lt.mpr (ha F ((Scheme.le_iff_specializes.mp hle).antisymm
        (Scheme.le_iff_specializes.mp h)).eq)) hF
    have hi := Order.coheight_add_one_le (lt_of_le_not_ge hle h)
    rw [show Order.coheight (p F.1) = 1 from (down p F).2, hy] at hi
    norm_num at hi
  obtain ⟨U, hu, hyu, huv⟩ := exists_isAffineOpen_mem_and_subset hyV
  have : Nonempty U := ⟨⟨y, hyu⟩⟩
  have := dominant p
  refine ⟨U, hu, hyu, inferInstance, exists_section_of_ord_nonneg Z hZ _ a hne ?_⟩
  intro z hz hc
  by_contra! h
  exact (huv (show p z ∈ U from hz)) (mem_iUnion₂.mpr
    ⟨⟨z, hc⟩, h, subset_closure (mem_singleton _)⟩)

variable [IsNoetherian S]
include hZ in
/-- Minimal-polynomial coefficients have no pole at a prime where the element is
regular at every prime above it. -/
lemma minpoly_ord (hS : ∀ s : S, IsIntegrallyClosed (S.presheaf.stalk s))
    (a : Z.functionField) (hne : a ≠ 0) (y : S) (hy : Order.coheight y = 1)
    (ha : ∀ F : PrimeDivisor Z, p F.1 = y → 0 ≤ Z.ord a F.1) (n : ℕ) :
    letI := dominant p
    letI := (functionFieldPullback p).toAlgebra
    0 ≤ S.ord ((minpoly S.functionField a).coeff n) y := by
  have := dominant p
  obtain ⟨U, hu, hyu, _, v, hv⟩ := regular_near p hZ a hne y hy ha
  have : Nonempty U := ⟨⟨y, hyu⟩⟩
  let R := Γ(S, U)
  let T := Γ(Z, p ⁻¹ᵁ U)
  let K := S.functionField
  let L := Z.functionField
  let := (functionFieldPullback p).toAlgebra
  let := (p.app U).hom.toAlgebra
  let : Algebra R L := ((functionFieldPullback p).comp (S.germToFunctionField U).hom).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R T L := IsScalarTower.of_algebraMap_eq' (RingHom.ext
    (functionFieldPullback_germ p U))
  have : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen S U hu
  have : IsIntegrallyClosed R := integrallyClosed_affine_sections S hS U hu
  have hvi : _root_.IsIntegral R v := (p.finite_app U hu).to_isIntegral v
  change algebraMap T L v = a at hv
  change 0 ≤ S.ord ((minpoly K a).coeff n) y
  rw [← hv, minpoly.isIntegrallyClosed_eq_field_fractions K L hvi, coeff_map]
  by_cases hz : (minpoly R v).coeff n = 0
  · simp [hz]
  exact ord_nonneg_of_section S U _ hz y hyu
end Chart

section Global
variable {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z]
    (hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))

include hZ in
/-- No affineness assumption on Z: a monic equation over global sections
can be checked on affine neighbourhoods of each prime. -/
lemma of_monic (a : Z.functionField) (hne : a ≠ 0) (P : Polynomial Γ(Z, ⊤))
    (hp : P.Monic) (he : P.eval₂ (Z.germToFunctionField ⊤).hom a = 0) :
    ∃ s : Γ(Z, ⊤), Z.germToFunctionField ⊤ s = a := by
  apply exists_section_of_ord_nonneg Z hZ ⊤ a hne
  intro z hz _
  obtain ⟨U, hu, hzu, hv⟩ := exists_isAffineOpen_mem_and_subset hz
  have : Nonempty U := ⟨⟨z, hzu⟩⟩
  let R := Γ(Z, U)
  let k := (Z.presheaf.map (homOfLE hv).op).hom
  have : IsFractionRing R Z.functionField := functionField_isFractionRing_of_isAffineOpen Z U hu
  have : IsIntegrallyClosed R := integrallyClosed_affine_sections Z hZ U hu
  have hi : _root_.IsIntegral R a := by
    refine ⟨P.map k, hp.map k, ?_⟩
    change (P.map k).eval₂ (Z.germToFunctionField U).hom a = 0
    rw [eval₂_map, show (Z.germToFunctionField U).hom.comp k = (Z.germToFunctionField ⊤).hom
      from RingHom.ext (germToFunctionField_map Z (homOfLE hv)), he]
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have h : v ≠ 0 := fun e ↦ hne (hv.symm.trans (by rw [e, map_zero]))
  rw [← hv]
  exact ord_nonneg_of_section Z U v h z hzu

include hX hZ in
/-- Hartogs for the Stein part of the cover, without constructing its normalization. -/
theorem from_cover (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (a : Z.functionField) (hne : a ≠ 0)
    (ha : ∀ F : PrimeDivisor Z, Order.coheight (Y.morphism (p F.1)) = 1 → 0 ≤ Z.ord a F.1) :
    ∃ s : Γ(Z, ⊤), Z.germToFunctionField ⊤ s = a := by
  have := dominant p
  let K := Y.variety.scheme.functionField
  let L := Z.functionField
  let := (functionFieldPullback p).toAlgebra
  have : Module.Finite K L := finite_fields p hZ
  let P := minpoly K a
  let α := (functionFieldPullback Y.morphism).comp (X.scheme.germToFunctionField ⊤).hom
  have hl : P ∈ Polynomial.lifts α := by
    rw [lifts_iff_coeff_lifts]
    intro n
    apply from_base hX Y
    intro E he
    exact minpoly_ord p hZ Y.normal a hne E.1 E.2 (fun F h ↦ ha F (by rw [h]; exact he)) n
  obtain ⟨Q, hq, _, hmonic⟩ := lifts_and_degree_eq_and_monic hl (minpoly.monic
    (Algebra.IsIntegral.isIntegral (R := K) a))
  let g := p ≫ Y.morphism
  refine of_monic hZ a hne (Q.map g.appTop.hom) (hmonic.map _) ?_
  have he : P.eval₂ (functionFieldPullback p) a = 0 := minpoly.aeval K a
  rw [← hq, eval₂_map] at he
  have hh : (Z.germToFunctionField ⊤).hom.comp g.appTop.hom = (functionFieldPullback p).comp α := by
    ext s
    change Z.germToFunctionField ⊤ (g.appTop s) = _
    rw [show Z.germToFunctionField ⊤ (g.appTop s) = functionFieldPullback g
      (X.scheme.germToFunctionField ⊤ s) from (functionFieldPullback_germ g ⊤ s).symm,
      functionFieldPullback_comp]
    rfl
  rw [eval₂_map, hh, he]
end Global

#print axioms from_base
#print axioms regular_near
#print axioms minpoly_ord
#print axioms of_monic
#print axioms from_cover
end Q478.Vanish57
