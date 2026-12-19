import TestPower60BranchLoss
import TestPower60EtaleForm
import TestPower60Ambient

/-! # The actual top form on the ambient variety of the projective stratum

The dimension is transported along the common open and then the étale
cover. The form witnesses the same divisor as the one in the obstruction. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.Wall58 Q478.TheoremSeven.Cone55
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} {Y : BirationalModel X} {x : X.scheme}

theorem model_dim_eq (Y : BirationalModel X) :
    topologicalKrullDim Y.variety.scheme = topologicalKrullDim X.scheme := by
  refine le_antisymm (model_dim_le Y) ?_
  have := Y.proper
  obtain ⟨V,i,oi,di,oj,dj⟩ := birat_of_over Y.morphism (model_birational Y)
  let j := i ≫ Y.morphism
  obtain ⟨z⟩ := j.denseRange.nonempty
  obtain ⟨v,e⟩ := (genericPoint_specializes (j z)).mem_open
    j.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  rw [Scheme.dim_eq_height (x := genericPoint X.scheme) (fun y ↦ genericPoint_specializes y),
    ← e, X.structural.height_eq_of_isOpenImmersion j,
    ← Y.variety.structural.height_eq_of_isOpenImmersion i]
  exact Scheme.height_le_dim _

/-- This obstruction only involves a smooth variety with a rational top
form, and the projective closed intersection on which the class survives. -/
def CanonicalLoss : Prop := ∃ (W : ComplexVariety) (_ : Smooth W.structural) (d : ℕ),
  topologicalKrullDim W.scheme = d ∧ ∃ (η : RationalTopForms W d) (K : WeilDivisor W.scheme),
    IsDivisorOfForm W d η K ∧ StratumLoss W K d

theorem BranchLoss.canonical (h : BranchLoss Y x) : CanonicalLoss := by
  obtain ⟨_,sm,d,dim,ω,K,form,W,_,p,fin,et,hs,_,_,_,_,bad⟩ := h
  obtain ⟨η,he⟩ := etale_form Y.variety W p hs form
  have sw : Smooth W.structural := by rw [hs]; infer_instance
  exact ⟨W,sw,d,(etale_dim Y W p hs).trans ((model_dim_eq Y).trans dim),η,_,he,bad⟩

#print axioms model_dim_eq
#print axioms BranchLoss.canonical
end Q478.Power60
