import PositiveSmoothRETFull
import OAI.NumberTheory.Transcendence.Geo.RET.Propagation
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Curves
namespace Positive
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {Y X : SFT (Sp ℂ)} {s : (Sp ℂ).pt ℂ}
  {E : Type} [TopologicalSpace E]

abbrev resolvePull (r : Y ⟶ X) (f : E → X.pt s) :=
  {z : Y.pt s × E // r.pt z.1 = f z.2}

theorem resolvePull_finite (r : Y ⟶ X) (f : E → X.pt s) (h : FinCovering f) :
    FinCovering (fun z : resolvePull r f => z.val.1) :=
  h.pullback (r.hom.continuous_an r.over)

theorem resolvePull_algebraize [Smooth Y.π] [T2Space E]
    (r : Y ⟶ X) (f : E → X.pt s) (h : FinCovering f)
    [ConnectedSpace (resolvePull r f)] :
    ∃ (T : SFT (Sp ℂ)) (p : T ⟶ Y) (e : resolvePull r f ≃ₜ T.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧
      (∀ z, p.pt (e z) = z.val.1) ∧
      (∀ t, r.pt (p.pt t) = f (e.symm t).val.2) := by
  have hp := resolvePull_finite r f h
  obtain ⟨T,p,e,hfin,het,he⟩ := smoothRETFull (fun z : resolvePull r f => z.val.1)
    hp.proper hp.covering.isLocalHomeomorph
  refine ⟨T,p,e,hfin,het,fun z => congrFun he z,?_⟩
  intro t
  have he' : p.pt t = (e.symm t).val.1 := by simpa using congrFun he (e.symm t)
  rw [he']
  exact (e.symm t).property

#print axioms resolvePull_algebraize
end
end Positive

