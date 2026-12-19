import TestPower60Trace

/-! The contribution of every closed stratum can be measured on the original
component, even though it lives on the given finite étale cover. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.TheoremSeven.Cone55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

lemma model_dim_le {X : ComplexVariety} (Y : BirationalModel X) :
    topologicalKrullDim Y.variety.scheme ≤ topologicalKrullDim X.scheme := by
  have := Y.proper
  obtain ⟨V,i,oi,di,oj,dj⟩ := birat_of_over Y.morphism (model_birational Y)
  obtain ⟨z⟩ := i.denseRange.nonempty
  obtain ⟨v,e⟩ := (genericPoint_specializes (i z)).mem_open
    i.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  rw [Scheme.dim_eq_height (x := genericPoint Y.variety.scheme) (fun y ↦ genericPoint_specializes y),
    ← e, Y.variety.structural.height_eq_of_isOpenImmersion i,
    ← X.structural.height_eq_of_isOpenImmersion (i ≫ Y.morphism)]
  exact Scheme.height_le_dim _

lemma etale_dim {X : ComplexVariety} (Y : BirationalModel X) [Smooth Y.variety.structural]
    (W : ComplexVariety) (p : W.scheme ⟶ Y.variety.scheme) [Etale p]
    (hs : W.structural = p ≫ Y.variety.structural) :
    topologicalKrullDim W.scheme = topologicalKrullDim Y.variety.scheme := by
  have : Smooth W.structural := by rw [hs]; infer_instance
  let y := genericPoint W.scheme
  rw [← W.structural.rdim_eq_dim y, hs, p.rdim_comp, p.rdim_of_etale,
    Nat.zero_add, Y.variety.structural.rdim_eq_dim]

#print axioms model_dim_le
#print axioms etale_dim
end Q478.Power60
