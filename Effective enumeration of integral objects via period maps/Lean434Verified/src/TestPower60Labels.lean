import TestPower60Separate
import TestThick60Double

/-! # One SNC family for all retained primes and the fractional boundary

On an étale cover a label may split.  We work with the actual prime ideals,
choose one splitting, and prove that the indexing map is injective. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {P : RationalWeilDivisor W.scheme}
    {K M Q J B L : WeilDivisor W.scheme} {v : ℚ} {m n : ℕ}
    {T : Fin n → W.scheme.IdealSheafData}

/-- The label of each prime is its ideal, rather than a set-theoretic support. -/
lemma split_primes (snc : W.structural.SNC T) {ι : Type} (E : ι → PrimeDivisor W.scheme)
    (inj : Function.Injective E) (cov : ∀ a, ∃ k, (E a).1 ∈ (T k).support) :
    W.structural.SNC (fun a ↦ centre (E a).1) ∧
    ∃ (r : ℕ) (H : Fin r → W.scheme.IdealSheafData) (q : Fin r → Fin n) (z : ι → Fin r),
      Splitting T H q ∧ W.structural.SNC H ∧
      (∀ i, IsIrreducible ((H i).support : Set W.scheme)) ∧ Function.Injective z ∧
      ∀ a, (E a).1 ∈ (H (z a)).support ∧ centre (E a).1 = H (z a) := by
  classical
  obtain ⟨r,H,q,s,ir,sp⟩ := snc.split
  have hit : ∀ a, ∃ i, (E a).1 ∈ (H i).support := by
    intro a
    by_contra! ht
    obtain ⟨k,hk⟩ := cov a
    exact (sp.forall_notMem (E a).1).mpr ht k hk
  choose z hz using hit
  have hi : Function.Injective z := by
    intro a b eq
    have hg := s.cartierLabels ir
    have ha := hg.eq_of_mem (E a).2 (hz a)
    rw [eq] at ha
    exact inj (Subtype.ext (ha.trans (hg.eq_of_mem (E b).2 (hz b)).symm))
  have ideal (a) := prime_label_ideal s ir (E a) (z a) (hz a)
  have eq : (fun a ↦ centre (E a).1) = H ∘ z := funext ideal
  exact ⟨eq.symm ▸ s.restrict hi,r,H,q,z,sp,s,ir,hi,fun a ↦ ⟨hz a,ideal a⟩⟩

open scoped Classical

lemma Separate.hits (sep : Separate W K M Q P v m J B L)
    (off : ∀ F : PrimeDivisor W.scheme, (∀ k, F.1 ∉ (T k).support) →
      (rationalize W.scheme K - P) F = 0 ∧ M F = 0)
    (F : PrimeDivisor W.scheme) (hF : F ∈ J.support ∪ B.support) : ∃ k, F.1 ∈ (T k).support := by
  by_contra! h
  have ho := off F h
  rcases Finset.mem_union.mp hF with hJ | hB
  · exact (sep.vertical F (Finsupp.mem_support_iff.mp hJ)).ne' ho.2
  · exact Finsupp.mem_support_iff.mp hB (sep.clear.off F ho).2

lemma Separate.disjoint_support (sep : Separate W K M Q P v m J B L) :
    Disjoint J.support B.support := by
  refine Finset.disjoint_left.mpr ?_
  intro F hF hB
  exact Finsupp.mem_support_iff.mp hB (sep.disjoint F ((sep.reduced F).resolve_left
    (Finsupp.mem_support_iff.mp hF)))

lemma finset_primes (snc : W.structural.SNC T) (S : Finset (PrimeDivisor W.scheme))
    (cov : ∀ F ∈ S, ∃ k, F.1 ∈ (T k).support) :
    W.structural.SNC (fun F : {F // F ∈ S} ↦ centre F.val.1) := by
  let E : {F // F ∈ S} → PrimeDivisor W.scheme := fun F ↦ F.val
  exact (split_primes (W := W) snc E (fun _ _ h ↦ Subtype.ext h) (fun F ↦ cov F.val F.property)).1

theorem Separate.labels (sep : Separate W K M Q P v m J B L) (snc : W.structural.SNC T)
    (off : ∀ F : PrimeDivisor W.scheme, (∀ k, F.1 ∉ (T k).support) →
      (rationalize W.scheme K - P) F = 0 ∧ M F = 0) :
    W.structural.SNC (fun F : {F // F ∈ J.support ∪ B.support} ↦ centre F.val.1) ∧
    W.structural.SNC (fun F : {F // F ∈ J.support} ↦ centre F.val.1) ∧
    Disjoint J.support B.support := by
  refine ⟨finset_primes (W := W) snc (J.support ∪ B.support) (sep.hits off),
    finset_primes (W := W) snc J.support ?_,sep.disjoint_support⟩
  exact fun F hF ↦ sep.hits off F (Finset.mem_union_left _ hF)

#print axioms Separate.hits
#print axioms Separate.disjoint_support
#print axioms finset_primes
#print axioms split_primes
#print axioms Separate.labels
end Q478.Power60
