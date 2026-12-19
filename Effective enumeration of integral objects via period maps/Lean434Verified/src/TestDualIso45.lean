import TestDualCurve45
import TestMovableDiv45
import TestUnitClass45

/-!
# The numerical intersection pairing on a smooth integral projective surface

A nonzero section splits into actual Cartier cuts and a unit. Very ample twisting
then puts every line class in the image of `dualClass`. Symmetry gives injectivity,
so the inverse is the intersection pairing. No curve-generation hypothesis is used.

Check: `bash work/bridge42/test.sh TestDualIso45 .3`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Scheme.IdealSheafData
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.DualCurve45
open Surface44

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π]
include π

/-- Twist `L` by a sufficiently high power of a very ample bundle. Both the twist
and the power are effective; the equality holds already for line bundles. -/
theorem exists_eff_div_eff [IsIntegral X] (L : X.Line) :
    ∃ P Q : X.Line, Eff P ∧ Eff Q ∧ L = P / Q := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have := IsProjective.isProper π
  obtain ⟨n, hn⟩ := ((ample_of_very ha).eventually_isVeryAmple_mul L π).exists
  exact ⟨A ^ n * L, A ^ n, hn.globallyGenerated.eff, ha.globallyGenerated.eff.pow n,
    (mul_div_cancel_left (A ^ n) L).symm⟩

variable [Smooth π] [IsIntegral X] (hd : topologicalKrullDim X = 2)
include hd

/-- Repetitions of a test in the list retain the multiplicity of its component. -/
theorem dualClass_sum_cuts (l : List (Numerical.Test X × X.Line))
    (hc : ∀ p ∈ l, ∃ s : X.Raw, Cut p.1.i p.2 s) :
    dualClass π hd (l.map fun p ↦ ev p.1).sum = numClass (l.map Prod.snd).prod := by
  induction l with
  | nil => simp [numClass_one π]
  | cons p l ih =>
    obtain ⟨s, hs⟩ := hc p List.mem_cons_self
    rw [List.map_cons, List.sum_cons, map_add, dualClass_ev_of_cut π hd hs,
      ih (fun q hq ↦ hc q (List.mem_cons_of_mem _ hq)), List.map_cons, List.prod_cons,
      numClass_mul π]

/-- The dual preimage of an effective class is a sum of curve evaluations. -/
theorem numClass_mem_range_of_eff {L : X.Line} (he : Eff L) :
    numClass L ∈ LinearMap.range (dualClass π hd) := by
  obtain ⟨a, ha, x, hx⟩ := he
  obtain ⟨l, M, b, e, hb, hu, hc⟩ := MovableDiv45.section_decomposition π hd ha
    (fun h ↦ hx.ne_zero (congrFun h x))
  refine ⟨(l.map fun p ↦ ev p.1).sum, ?_⟩
  rw [e, numClass_mul π, UnitClass45.numClass_eq_zero_of_unit π hb hu, add_zero]
  exact dualClass_sum_cuts π hd l fun p hp ↦ (hc p hp).1

/-- All line classes come from the dual, without a sign restriction. -/
theorem numClass_mem_range (L : X.Line) : numClass L ∈ LinearMap.range (dualClass π hd) := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := exists_eff_div_eff π L
  rw [numClass_div π]
  exact Submodule.sub_mem _ (numClass_mem_range_of_eff π hd hP)
    (numClass_mem_range_of_eff π hd hQ)

/-- Pass to the full real span in the defining ambient space of `NOne`. -/
theorem dualClass_surjective : Function.Surjective (dualClass π hd) := by
  have h : NOne X ≤ (LinearMap.range (dualClass π hd)).map (NOne X).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, rfl⟩
    exact ⟨numClass L, numClass_mem_range π hd L, rfl⟩
  intro z
  obtain ⟨w, ⟨F, hF⟩, hw⟩ := h z.property
  exact ⟨F, hF.trans (Subtype.ext hw)⟩

/-- Symmetry tests equality on all classes once surjectivity is known. -/
theorem dualClass_injective : Function.Injective (dualClass π hd) := by
  intro F G h
  apply LinearMap.ext
  intro v
  obtain ⟨H, rfl⟩ := dualClass_surjective π hd v
  rw [dualClass_symmetric π hd F H, h, dualClass_symmetric π hd G H]

theorem dualClass_bijective : Function.Bijective (dualClass π hd) :=
  ⟨dualClass_injective π hd, dualClass_surjective π hd⟩

/-- The curve-to-divisor map is an isomorphism on a smooth integral projective surface. -/
def dualClassEquiv : (NOne X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] NOne X :=
  LinearEquiv.ofBijective (dualClass π hd) (dualClass_bijective π hd)

/-- Intersection of two real numerical divisor classes. -/
def pair : NOne X →ₗ[ℝ] NOne X →ₗ[ℝ] ℝ :=
  (dualClassEquiv π hd).symm.toLinearMap

theorem pair_dualClass_eq (F : NOne X →ₗ[ℝ] ℝ) : pair π hd (dualClass π hd F) = F :=
  (dualClassEquiv π hd).symm_apply_apply F

theorem pair_dualClass (F : NOne X →ₗ[ℝ] ℝ) (v : NOne X) :
    pair π hd (dualClass π hd F) v = F v := by
  rw [pair_dualClass_eq]

theorem dualClass_pair (v : NOne X) : dualClass π hd (pair π hd v) = v :=
  (dualClassEquiv π hd).apply_symm_apply v

theorem pair_cut {t : Numerical.Test X} {B : X.Line} {s : X.Raw}
    (hc : Cut t.i B s) (v : NOne X) : pair π hd (numClass B) v = Surface44.ev t v := by
  rw [← dualClass_ev_of_cut π hd hc, pair_dualClass]

theorem pair_symm (u v : NOne X) : pair π hd u v = pair π hd v u := by
  obtain ⟨F, rfl⟩ := dualClass_surjective π hd u
  obtain ⟨G, rfl⟩ := dualClass_surjective π hd v
  rw [pair_dualClass, pair_dualClass, dualClass_symmetric π hd F G]

theorem pair_dualClass_right (v : NOne X) (F : NOne X →ₗ[ℝ] ℝ) :
    pair π hd v (dualClass π hd F) = F v := by
  rw [pair_symm, pair_dualClass]

#check dualClass_surjective
#check dualClassEquiv
#check pair
#check pair_symm
#check pair_cut
#check pair_dualClass
#print axioms exists_eff_div_eff
#print axioms numClass_mem_range_of_eff
#print axioms dualClass_surjective
#print axioms dualClass_injective
#print axioms dualClassEquiv
#print axioms pair_symm
#print axioms pair_cut
#print axioms pair_dualClass
#print axioms dualClass_pair
#print axioms pair_dualClass_right
end Positive.Active.Deng.SatSingular.DualCurve45
end
