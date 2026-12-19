import TestPower60Minimal
import TestPower60Visible

/-! # A single lift detected on every component of a minimal reduced jump

Keeping the time, target and cohomology class fixed is essential. Minimality
here concerns actual lifts, not the dimensions of cohomology groups. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable (W : ComplexVariety) [Smooth W.structural] (hw : W.IsNormal) (D : WeilDivisor W.scheme)
    (E : PrimeDivisor W.scheme) (j : ℤ) (c : (divMod W hw D).H j)

/-- Nonzero ordinary restriction is precisely failure to lift past this prime. -/
lemma restrict_iff_no_lift :
    let i := embed D (D - Finsupp.single E 1)
    (i.map𝒪.unitMod (divMod W hw D)).H j c ≠ 0 ↔
      ¬ ∃ b, (inc W hw D (D - Finsupp.single E 1) (drop_le D E)).H j b = c := by
  intro i
  exact (prime_restriction_nonzero_iff W hw D E i (prime_range D E) j c).trans
    (not_congr ((exact_wall W hw D _ (drop_le D E)).les.mid j c))

variable {A : RationalWeilDivisor W.scheme} {M : WeilDivisor W.scheme} {v u : ℚ}

lemma all_ties (win : window A M D v) (tie : ties A M D v E = 1)
    (same : ∀ F, M F = 0 → D F = rounded A M u F)
    (nonzero : let i := embed D (D - Finsupp.single E 1)
               (i.map𝒪.unitMod (divMod W hw D)).H j c ≠ 0) :
    ∃ (Q : WeilDivisor W.scheme) (l : ∀ F, Q F ≤ D F) (b : (divMod W hw Q).H j),
      (inc W hw D Q l).H j b = c ∧ window A M Q v ∧
      (∀ F, M F = 0 → Q F = rounded A M u F) ∧
      (∃ F, ties A M Q v F = 1) ∧
      ∀ F, ties A M Q v F = 1 →
        let i := embed Q (Q - Finsupp.single F 1)
        (i.map𝒪.unitMod (divMod W hw Q)).H j b ≠ 0 := by
  classical
  let P := fun Q : WeilDivisor W.scheme ↦ ∃ (l : ∀ F, Q F ≤ D F) (a : (divMod W hw Q).H j),
    (inc W hw D Q l).H j a = c
  have yes : P D := by
    refine ⟨fun _ ↦ le_rfl,c,?_⟩
    have e : inc W hw D D (fun _ ↦ le_rfl) = ModSh.Hom.id _ := by
      ext x : 2; exact LinearMap.ext fun _ ↦ rfl
    rw [e,ModSh.Hom.id_H]; rfl
  have no : ¬ P (rounded A M v) := by
    rintro ⟨l,z,hz⟩
    let U : WeilDivisor W.scheme := D - Finsupp.single E 1
    have le : ∀ F, rounded A M v F ≤ U F := by
      intro F
      by_cases h : E = F
      · subst F
        rw [ties,Finsupp.sub_apply] at tie
        rw [show U E = D E - 1 by simp [U]]
        omega
      · simpa [U,h] using l F
    have e : inc W hw D (rounded A M v) l =
        (inc W hw D U (drop_le D E)).comp (inc W hw U (rounded A M v) le) := by
      ext x : 2; exact LinearMap.ext fun _ ↦ rfl
    rw [e,ModSh.Hom.comp_H,AddMonoidHom.comp_apply] at hz
    exact (restrict_iff_no_lift W hw D E j c).mp nonzero ⟨_,hz⟩
  obtain ⟨Q,l,w,⟨_,b,hb⟩,ex,minimal⟩ := tighten win P yes no
  refine ⟨Q,l,b,hb,w,?_,ex,?_⟩
  · intro F hF
    have eq : rounded A M v F = rounded A M u F := by simp [hF]
    refine le_antisymm ((l F).trans_eq (same F hF)) ?_
    rw [← eq,rounded_apply]
    exact Int.ceil_le.mpr (w F).1
  · intro F hF
    apply (restrict_iff_no_lift W hw Q F j b).mpr
    rintro ⟨z,hz⟩
    let U : WeilDivisor W.scheme := Q - Finsupp.single F 1
    let hl := fun G ↦ (drop_le Q F G).trans (l G)
    have e : inc W hw D U hl = (inc W hw D Q l).comp (inc W hw Q U (drop_le Q F)) := by
      ext x : 2; exact LinearMap.ext fun _ ↦ rfl
    apply minimal F hF
    refine ⟨hl,z,?_⟩
    rw [e,ModSh.Hom.comp_H,AddMonoidHom.comp_apply,hz]
    exact hb

#print axioms restrict_iff_no_lift
#print axioms all_ties
end Q478.Power60
