import TestPower60AllTies
import TestPower60Fixed

/-! # Tightening the actual lift over a fixed first wall

The source over the wall changes, but its image is the specified connecting
class, not a class selected after minimizing the support. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {A : RationalWeilDivisor W.scheme}
    {D R Q M : WeilDivisor W.scheme} {j : ℤ} {v u : ℚ}

lemma lift_trans (l : ∀ G, R G ≤ D G) (m : ∀ G, Q G ≤ R G)
    {a : (divMod W hw D).H j} {c : (divMod W hw R).H j} {b : (divMod W hw Q).H j}
    (hc : (inc W hw D R l).H j c = a) (hb : (inc W hw R Q m).H j b = c) :
    (inc W hw D Q (fun F ↦ (m F).trans (l F))).H j b = a := by
  have e : inc W hw D Q (fun F ↦ (m F).trans (l F)) =
      (inc W hw D R l).comp (inc W hw R Q m) := by
    ext x : 2; exact LinearMap.ext fun _ ↦ rfl
  rw [e,ModSh.Hom.comp_H,AddMonoidHom.comp_apply,hb,hc]

structure Tight (W : ComplexVariety) (hw : W.IsNormal) (A : RationalWeilDivisor W.scheme)
    (M : WeilDivisor W.scheme) (u v : ℚ) (j : ℤ) (a : (divMod W hw (rounded A M u)).H j)
    (Q : WeilDivisor W.scheme) (b : (divMod W hw Q).H j) : Prop where
  le : ∀ F, Q F ≤ rounded A M u F
  image : (inc W hw (rounded A M u) Q le).H j b = a
  win : window A M Q v
  same : ∀ F, M F = 0 → Q F = rounded A M u F
  active : (ties A M Q v).support.Nonempty
  detect : ∀ F ∈ (ties A M Q v).support,
    ((embed Q (Q - Finsupp.single F 1)).map𝒪.unitMod (divMod W hw Q)).H j b ≠ 0

theorem tighten_lift [Smooth W.structural] {F : PrimeDivisor W.scheme}
    (win : window A M R v) (tie : ties A M R v F = 1)
    (same : ∀ G, M G = 0 → R G = rounded A M u G)
    (l : ∀ G, R G ≤ rounded A M u G) {a : (divMod W hw (rounded A M u)).H j}
    (c : (divMod W hw R).H j) (hc : (inc W hw (rounded A M u) R l).H j c = a)
    (nonzero : ((embed R (R - Finsupp.single F 1)).map𝒪.unitMod (divMod W hw R)).H j c ≠ 0) :
    ∃ (Q : WeilDivisor W.scheme) (b : (divMod W hw Q).H j),
      (∀ G, Q G ≤ R G) ∧ Tight W hw A M u v j a Q b := by
  obtain ⟨Q,m,b,hb,w,eq,⟨E,he⟩,det⟩ := all_ties W hw R F j c win tie same nonzero
  refine ⟨Q,b,m,fun G ↦ (m G).trans (l G),lift_trans l m hc hb,w,eq,
    ⟨E,Finsupp.mem_support_iff.mpr (by rw [he]; norm_num)⟩,?_⟩
  intro G hG
  exact det G ((tie_spec w G).1.resolve_left (Finsupp.mem_support_iff.mp hG))

#print axioms lift_trans
#print axioms Tight
#print axioms tighten_lift
end Q478.Power60
