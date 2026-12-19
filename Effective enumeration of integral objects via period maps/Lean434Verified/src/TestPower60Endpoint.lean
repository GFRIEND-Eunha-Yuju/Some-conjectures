import TestPower60Sweep
import TestPower60Limits

/-! Endpoint on a single projective intersection. All arrows go back to the specified initial restriction. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
open scoped Classical

variable {W : ComplexVariety} {hw : W.IsNormal} {Q K M J B L : WeilDivisor W.scheme}
    {P : RationalWeilDivisor W.scheme} {v u : ℚ} {j m d : ℕ} {q : ℤ}
    {b : (divMod W hw Q).H q}

lemma primeSum_coeff {X : Scheme.{0}} {S : Finset (PrimeDivisor X)}
    (w : Finset ↥S) (E : PrimeDivisor X) :
    primeSum w E = if E ∈ w.image Subtype.val then 1 else 0 := by
  induction w using Finset.induction_on with
  | empty => simp [primeSum]
  | @insert F t hf ih =>
    have hsum : primeSum (insert F t) = Finsupp.single F.val 1 + primeSum t := Finset.sum_insert hf
    rw [hsum,Finsupp.add_apply,ih,Finset.image_insert]
    by_cases h : F.val = E
    · subst E
      have hn : F.val ∉ t.image Subtype.val := by
        rintro he
        obtain ⟨G,mem,e⟩ := Finset.mem_image.mp he
        exact hf ((Subtype.ext e : G = F) ▸ mem)
      simp [hn]
    · simp [Ne.symm h]

lemma primeSum_support {X : Scheme.{0}} {S : Finset (PrimeDivisor X)} (w : Finset ↥S) :
    (primeSum w).support = w.image Subtype.val := by
  ext E
  rw [Finsupp.mem_support_iff,primeSum_coeff]
  split <;> simp_all

/-- This keeps a nonzero class in exactly the original degree. The remaining
integral summands are precisely the labels cutting out this stratum. -/
def Endpoint (W : ComplexVariety) (hw : W.IsNormal) (Q J B : WeilDivisor W.scheme)
    (q : ℤ) (b : (divMod W hw Q).H q) (j d : ℕ) (F : ↥J.support) : Prop :=
  ∃ (w : Finset ↥J.support), F ∈ w ∧ j + w.card ≤ d ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ W.scheme) (_ : IsClosedImmersion i),
      i.ker = multiIdeal (centres J.support) (w : Set ↥J.support) ∧
      IsProjective (i ≫ W.structural) ∧ Smooth (i ≫ W.structural) ∧
      (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i) ∧
      topologicalKrullDim Z + (w.card : WithBot ℕ∞) = topologicalKrullDim W.scheme ∧
      (j : WithBot ℕ∞) ≤ topologicalKrullDim Z ∧
      ∃ a : (i.map𝒪.pullMod (divMod W hw (Q - J + primeSum w))).H q,
        a ≠ 0 ∧ Route b F.val i (Q - J + primeSum w) a

lemma Packet.endpoint (pack : Packet W hw K M Q P v m J B L q b)
    {a : (divMod W hw (rounded (rationalize W.scheme K - P) M u)).H q}
    (tight : Tight W hw (rationalize W.scheme K - P) M u v q a Q b)
    (hj : q = (j : ℤ)) (bd : topologicalKrullDim W.scheme ≤ d)
    (F : ↥J.support) (proj : IsProjective (embed Q (Q - Finsupp.single F.val 1) ≫ W.structural)) :
    Endpoint W hw Q J B q b j d F := by
  subst q
  obtain ⟨sep,_,disj,allS,snc,_,_⟩ := pack
  have h := tight.detect F.val (by rw [← sep.part]; exact F.property)
  obtain ⟨w,mem,Z,i,ci,hi,z,nz,r⟩ := sweep_from_prime snc sep.reduced F h
  obtain ⟨pr,sm,res,dim,deg,bound⟩ := stratum_limits snc allS disj w F mem proj i hi nz
  have le : j + w.card ≤ d := by exact_mod_cast (bound.trans bd)
  exact ⟨w,mem,le,Z,i,ci,hi,pr,sm,res,dim,deg,z,nz,r⟩

#print axioms primeSum_coeff
#print axioms primeSum_support
#print axioms Endpoint
#print axioms Packet.endpoint
end Q478.Power60
