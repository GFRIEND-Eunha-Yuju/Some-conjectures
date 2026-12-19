import PositiveResolveRET
import PositiveResolveRETPBC
import PositiveResolveRETAssembly

open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem resolveFiberFull {T N : Scheme.{0}} (q : T ⟶ N) [IsProper q]
    (hq : IntegralLLP q) (b : N.pt ℂ) : ConnectedSpace ↥(pullback q b.hom) := by
  letI : EtProperBaseChange.{0} := EtProperBaseChange.assembledQ478
  exact resolveProperFiber q hq b

theorem resolveRETFull {Y X : SFT (Sp ℂ)} [Smooth Y.π] {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    (r : Y ⟶ X) [IsProper r.hom] (hr : IntegralLLP r.hom)
    (f : E → X.pt s) (h : FinCovering f) :
    ∃ (T : SFT (Sp ℂ)) (p : T ⟶ Y) (e : resolvePull r f ≃ₜ T.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ IsProper (p.hom ≫ r.hom) ∧
      (∀ z, p.pt (e z) = z.val.1) ∧
      (∀ t, r.pt (p.pt t) = f (e.symm t).val.2) :=
  resolveRET r (fun b => resolveFiberFull r.hom hr b.val) f h

#print axioms resolveFiberFull
#print axioms resolveRETFull
end Positive

