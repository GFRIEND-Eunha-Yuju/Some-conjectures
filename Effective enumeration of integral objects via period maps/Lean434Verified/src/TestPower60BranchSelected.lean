import TestPower60BranchDim

/-! # The selected prime sum is the actual adjunction twist

Work directly with the original finite subset of labels. The normal-crossing
hypothesis and the generic points give equality of ideal sheaves, even at
higher-codimension intersections. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 700000

variable {W : ComplexVariety} {S : Finset (PrimeDivisor W.scheme)}
    {w : Finset ↥S} {D : W.scheme.Line} {g : Frames W}

lemma selected_cut (hw : W.IsNormal) (snc : W.structural.SNC (centres S))
    (model : Models W (primeSum w) g D) :
    ∃ a, D.Reg a ∧ Cut W (primeSum w) a (∏ i : ↥w, centres S i.val) := by
  let B := primeSum w
  have gen (i : ↥w) : IsGenericPoint i.val.val.1 ((centres S i.val).support : Set W.scheme) := by
    change IsGenericPoint _ ((centre i.val.val.1).support : Set W.scheme)
    rw [Principal58.centre,coe_support_vanishingIdeal]
    exact isGenericPoint_closure
  have off (E : PrimeDivisor W.scheme) (ho : ∀ i : ↥w, E.1 ∉ (centres S i.val).support) : B E = 0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [primeSum_support]
    intro e
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp e
    exact ho ⟨i,hi⟩ (gen ⟨i,hi⟩).mem
  have eff (E) : 0 ≤ B E := by rw [primeSum_coeff]; split <;> simp
  have ord1 (E : PrimeDivisor W.scheme) : W.scheme.ord (1 : W.scheme.functionFieldˣ).val E.1 = 0 := by
    have e := ord_pow W.scheme (1 : W.scheme.functionField) one_ne_zero 0 E.1
    simp only [pow_zero,Nat.cast_zero,zero_mul] at e
    exact e
  obtain ⟨s,reg,val,_⟩ := model.section_of_ord hw 1 (fun E ↦ by rw [ord1,zero_add]; exact eff E)
  obtain ⟨N,cut⟩ := model.cut reg 1 val
  have p1 : principalDivisor W.scheme 1 = 0 := by
    ext E
    rw [principalDivisor_apply,ord1,Finsupp.zero_apply]
  rw [p1,zero_add] at cut
  have sub : W.structural.SNC (fun i : ↥w ↦ centres S i.val) :=
    snc.restrict (show Function.Injective (Subtype.val : ↥w → ↥S) from Subtype.val_injective)
  have eq := cut.snc_product sub (fun i ↦ (gen i).isIrreducible) off (e := fun i ↦ i.val.val) gen
  have one (i : ↥w) : (primeSum w i.val.val).toNat = 1 := by
    rw [primeSum_coeff,ite_eq_left (Finset.mem_image_of_mem _ i.property)]; rfl
  simp only [one,pow_one] at eq
  exact ⟨s,reg,eq ▸ cut⟩

#print axioms selected_cut
end Q478.Power60
