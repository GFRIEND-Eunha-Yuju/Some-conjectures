import TestPower60Residual
import TestPower60Ambient

/-! Absolute projectivity, actual residual boundary, and the sharp degree bound on any model of the intersection. -/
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
variable {W : ComplexVariety} {hw : W.IsNormal} {Q R J B : WeilDivisor W.scheme}
    {j : ℕ} {Z : Scheme.{0}}

lemma stratum_limits (snc : W.structural.SNC (centres J.support))
    (allS : W.structural.SNC (centres (J.support ∪ B.support))) (disj : Disjoint J.support B.support)
    (w : Finset ↥J.support) (F : ↥J.support) (hf : F ∈ w)
    (proj : IsProjective (embed Q (Q - Finsupp.single F.val 1) ≫ W.structural))
    (i : Z ⟶ W.scheme) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal (centres J.support) (w : Set ↥J.support))
    {a : (i.map𝒪.pullMod (divMod W hw R)).H j} (ha : a ≠ 0) :
    IsProjective (i ≫ W.structural) ∧ Smooth (i ≫ W.structural) ∧
    (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i) ∧
    topologicalKrullDim Z + (w.card : WithBot ℕ∞) = topologicalKrullDim W.scheme ∧
    (j : WithBot ℕ∞) ≤ topologicalKrullDim Z ∧
    ((j + w.card : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim W.scheme := by
  have := snc.smooth
  have le : centre F.val.1 ≤ i.ker := by
    rw [hi]
    exact le_iSup (fun k : ↥(w : Set ↥J.support) ↦ centres J.support k.val) ⟨F,hf⟩
  have pr := projective_on_prime W Q F.val proj i le
  have rest := residual_snc allS disj w i hi
  have hv : (divMod W hw R).VB := fun y ↦ (line W hw R (smooth_equation W R) y).vbAt
  have hn := (i.map𝒪.isBC_unitMod (divMod W hw R)).qc hv.fp.qc
  have := i.isClosedEmbedding.isInducing.noetherianSpace
  have bound := degree_le_of_projective (i ≫ W.structural) hn ha
  have dim := snc_intersection_dim snc (w : Set ↥J.support) i hi (nonempty_of_H_ne_zero ha)
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset] at dim
  refine ⟨pr,rest.smooth,rest,dim,bound,?_⟩
  rw [Nat.cast_add,← dim]
  exact add_le_add bound le_rfl

lemma limit_on_base {X : ComplexVariety} (Y : BirationalModel X) [Smooth Y.variety.structural]
    (p : W.scheme ⟶ Y.variety.scheme) [Etale p] (hs : W.structural = p ≫ Y.variety.structural)
    {d k : ℕ} (dim : topologicalKrullDim X.scheme = d)
    (bound : (k : WithBot ℕ∞) ≤ topologicalKrullDim W.scheme) : k ≤ d := by
  rw [etale_dim Y W p hs] at bound
  have h := (bound.trans (model_dim_le Y)).trans_eq dim
  exact_mod_cast h

#print axioms stratum_limits
#print axioms limit_on_base
end Q478.Power60
