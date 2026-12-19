import TestPower60Advance

/-! Exhaust every coefficient-one label, keeping the fractional labels uncut.
The endpoint class is reached by one path, not by intersecting images of
several separately obtained lifts. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {Q J : WeilDivisor W.scheme} {q : ℤ}
    {b : (divMod W hw Q).H q} {F : PrimeDivisor W.scheme} {S : Finset (PrimeDivisor W.scheme)}

def primeSum {X : Scheme.{0}} {S : Finset (PrimeDivisor X)} (s : Finset ↥S) : WeilDivisor X :=
  ∑ E ∈ s, Finsupp.single E.val 1

lemma primeSum_insert {G : ↥S} {s : Finset ↥S} (hg : G ∉ s) :
    primeSum (insert G s) = Finsupp.single G.val 1 + primeSum s := Finset.sum_insert hg

lemma primeSum_all (red : ∀ E, J E = 0 ∨ J E = 1) : primeSum (Finset.univ : Finset ↥J.support) = J := by
  calc
    _ = ∑ E : ↥J.support, Finsupp.single E.val (J E.val) := by
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [(red E.val).resolve_left (Finsupp.mem_support_iff.mp E.property)]
    _ = ∑ E ∈ J.support, Finsupp.single E (J E) := Finset.sum_attach J.support (fun E ↦ Finsupp.single E (J E))
    _ = J := Finsupp.sum_single J

lemma Reached.sweep (snc : W.structural.SNC (centres S)) (D : WeilDivisor W.scheme)
    (t s : Finset ↥S) (disj : ∀ G ∈ t, G ∉ s)
    (h : Reached b F (multiIdeal (centres S) (s : Set ↥S)) (D + primeSum s + primeSum t)) :
    ∃ w : Finset ↥S, s ⊆ w ∧ Reached b F (multiIdeal (centres S) (w : Set ↥S)) (D + primeSum w) := by
  induction t using Finset.induction_on generalizing s with
  | empty => exact ⟨s,Finset.Subset.refl _,by simpa [primeSum] using h⟩
  | @insert G t ht ih =>
    have hg := disj G (Finset.mem_insert_self _ _)
    have rest : ∀ E ∈ t, E ∉ s := fun E he ↦ disj E (Finset.mem_insert_of_mem he)
    rcases h.step snc G hg with low | cut
    · have e : D + primeSum s + primeSum (insert G t) - Finsupp.single G.val 1 =
          D + primeSum s + primeSum t := by rw [primeSum_insert ht]; abel
      rw [e] at low
      exact ih s rest low
    · have e : D + primeSum s + primeSum (insert G t) =
          D + primeSum (insert G s) + primeSum t := by rw [primeSum_insert ht,primeSum_insert hg]; abel
      rw [e,← Finset.coe_insert] at cut
      have dis : ∀ E ∈ t, E ∉ insert G s := by
        intro E he he'
        rcases Finset.mem_insert.mp he' with rfl | he''
        · exact ht he
        · exact rest E he he''
      obtain ⟨w,le,hw⟩ := ih (insert G s) dis cut
      exact ⟨w,(Finset.subset_insert _ _).trans le,hw⟩

theorem sweep_from_prime (snc : W.structural.SNC (centres J.support))
    (red : ∀ E, J E = 0 ∨ J E = 1) (E : ↥J.support)
    (hc : ((embed Q (Q - Finsupp.single E.val 1)).map𝒪.unitMod (divMod W hw Q)).H q b ≠ 0) :
    ∃ w : Finset ↥J.support, E ∈ w ∧
      Reached b E.val (multiIdeal (centres J.support) (w : Set ↥J.support)) (Q - J + primeSum w) := by
  let t := (Finset.univ : Finset ↥J.support).erase E
  have he : E ∉ t := Finset.notMem_erase _ _
  have ht : primeSum ({E} : Finset ↥J.support) + primeSum t = J := by
    have eq : insert E t = Finset.univ := Finset.insert_erase (Finset.mem_univ E)
    rw [show primeSum ({E} : Finset ↥J.support) = Finsupp.single E.val 1 by simp [primeSum],
      ← primeSum_insert he,eq,primeSum_all red]
  have init : Reached b E.val (multiIdeal (centres J.support) (↑({E} : Finset ↥J.support)))
      (Q - J + primeSum {E} + primeSum t) := by
    rw [add_assoc,ht,sub_add_cancel]
    refine ⟨_,embed Q (Q - Finsupp.single E.val 1),inferInstance,?_,_,hc,.start hc⟩
    rw [prime_embed_ker]
    simp only [Finset.coe_singleton,multiIdeal,iSup_subtype,iSup_singleton,centres]
  obtain ⟨w,sub,h⟩ := Reached.sweep snc (Q-J) t {E}
    (fun G hG h ↦ he ((Finset.mem_singleton.mp h) ▸ hG)) init
  exact ⟨w,sub (Finset.mem_singleton_self _),h⟩

#print axioms primeSum_all
#print axioms Reached.sweep
#print axioms sweep_from_prime
end Q478.Power60
