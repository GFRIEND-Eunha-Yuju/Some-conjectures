import TestPower60Loss
import TestTwist58Reduced

/-! # The detected prime is an actual smooth projective stratum

We split the étale inverse images of the labels.  No irreducibility of an
inverse image is assumed.  The entire remaining boundary restricts to an
SNC family on the same reduced prime. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {Z T : Scheme.{0}}

lemma ker_eq_label (i : T ⟶ Z) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced T]
    (J : Z.IdealSheafData) [AlgebraicGeometry.IsReduced J.subscheme]
    (h : range i = (J.support : Set Z)) : i.ker = J := by
  apply le_antisymm
  · rw [le_iff_support]
    change (J.support : Set Z) ⊆ (i.ker.support : Set Z)
    rw [Scheme.Hom.support_ker,← h]
    exact subset_closure
  · rw [← comap_eq_bot_iff, ← support_eq_top_iff, support_comap]
    exact eq_top_iff.mpr fun x _ ↦ h.le (mem_range_self _)

lemma prime_range (D : WeilDivisor Z) (F : PrimeDivisor Z) :
    range (embed D (D - Finsupp.single F 1)) = closure ({F.1} : Set Z) := by
  rw [range_embed]
  apply congrArg closure
  ext x
  constructor
  · rintro ⟨G,rfl,h⟩
    by_contra ne
    have e : F ≠ G := fun eq ↦ ne (congrArg Subtype.val eq.symm)
    exact h (by simp [e])
  · rintro rfl
    exact ⟨F,rfl,by simp; omega⟩

theorem smooth_prime (W : ComplexVariety) {n : ℕ} {B : Fin n → W.scheme.IdealSheafData}
    (snc : W.structural.SNC B) (ir : ∀ k, IsIrreducible ((B k).support : Set W.scheme))
    (D : WeilDivisor W.scheme) (F : PrimeDivisor W.scheme) (k : Fin n) (mem : F.1 ∈ (B k).support) :
    let i := embed D (D - Finsupp.single F 1)
    i.ker = B k ∧ Smooth (i ≫ W.structural) ∧
    (i ≫ W.structural).SNC (fun l : {l // l ≠ k} ↦ (B l.val).comap i) := by
  let i := embed D (D - Finsupp.single F 1)
  have := snc.reduced_label k
  have hg := snc.cartierLabels ir
  have hr : range i = ((B k).support : Set W.scheme) := by
    rw [prime_range,hg.eq_of_mem F.2 mem]
    exact hg.generic k
  have hk := ker_eq_label i (B k) hr
  have h := snc.stratum_one k hk
  exact ⟨hk,h.smooth,h⟩

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X) [IsProjective Y.morphism]
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme)) (W : ComplexVariety)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p]
    (hs : W.structural = p ≫ Y.variety.structural)
include hx hs in
theorem projective_prime (D : WeilDivisor W.scheme) (F : PrimeDivisor W.scheme)
    (atx : Y.morphism (p F.1) = x) :
    IsProjective (embed D (D - Finsupp.single F 1) ≫ W.structural) := by
  have := Y.proper
  have : IsProjective (p ≫ Y.morphism) := by
    obtain ⟨_,ha⟩ := IsProjective.exists_isAmple Y.morphism
    exact (ha.pull_affine p).isProjective _
  rw [hs, ← Y.over_base, ← Category.assoc p Y.morphism]
  apply difference_projective D _ _ _ x hx
  intro G h
  by_cases e : F = G
  · subst G; exact atx
  · exact False.elim (h (by simp [e]))

#print axioms ker_eq_label
#print axioms prime_range
#print axioms smooth_prime
#print axioms projective_prime
end Q478.Power60
