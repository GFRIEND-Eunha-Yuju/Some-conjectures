import PositiveResolveRETBase
import PositiveResolveRETConnected
import PositiveResolveRETFiber

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Curves
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
variable {Y X : SFT (Sp ℂ)} {s : (Sp ℂ).pt ℂ}
  {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]

theorem resolveRET [Smooth Y.π] (r : Y ⟶ X) [IsProper r.hom]
    (hc : ∀ b : X.pt s, ConnectedSpace ↥(Limits.pullback r.hom b.val.hom))
    (f : E → X.pt s) (h : FinCovering f) :
    ∃ (T : SFT (Sp ℂ)) (p : T ⟶ Y) (e : resolvePull r f ≃ₜ T.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ IsProper (p.hom ≫ r.hom) ∧
      (∀ z, p.pt (e z) = z.val.1) ∧
      (∀ t, r.pt (p.pt t) = f (e.symm t).val.2) := by
  have hr : IsProperMap (r.pt : Y.pt s → X.pt s) := r.hom.isProperMap_an r.over
  have : ConnectedSpace (resolvePull r f) :=
    connected_pullback _ hr (fun b => retFiber r s b (hc b)) f h.proper.continuous
  obtain ⟨T,p,e,hp,het,h₁,h₂⟩ := resolvePull_algebraize r f h
  exact ⟨T,p,e,hp,het,inferInstance,h₁,h₂⟩

#print axioms resolveRET
end
end Positive
