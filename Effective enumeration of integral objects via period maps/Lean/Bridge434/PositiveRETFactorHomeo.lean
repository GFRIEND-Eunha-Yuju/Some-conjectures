import PositiveProperFactor
import PositiveFiberHomeo
import PositiveResolveRETSecond
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_factor_homeo {T X : SchFT ℂ} {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E]
    (q : T ⟶ X) [IsProper q.hom] [Smooth T.π]
    (f : E → X.pt s) (h : FinCovering f) (u : T.pt s → E)
    (hu : IsProperMap u) (hc : ∀ b, ConnectedSpace ↥(u ⁻¹' {b}))
    (he : ∀ t, f (u t) = q.pt t) :
    ∃ (B : SchFT ℂ) (v : T ⟶ B) (p : B ⟶ X) (e : B.pt s ≃ₜ E),
      v ≫ p = q ∧ IsFinite p.hom ∧ IsProper v.hom ∧ IntegralLLP v.hom ∧
      (∀ t, e (v.pt t) = u t) ∧ ∀ b, f (e b) = p.pt b := by
  obtain ⟨B,v,p,hq,hp,hv,hl,hd⟩ := proper_factor q
  have hh (t : T.pt s) : f (u t) = p.pt (v.pt t) := by
    rw [he, ← hq]
    rfl
  have hf (c : X.pt s) : ((p.pt : B.pt s → X.pt s) ⁻¹' {c}).Finite :=
    Set.finite_coe_iff.mp (p.finite_pointsFiber c)
  obtain ⟨e,h₁,h₂⟩ := fiber_homeo v.pt u p.pt f
    (v.hom.isProperMap_an v.over) hu hh hd hc h.finite_fiber hf
  exact ⟨B,v,p,e,hq,hp,hv,hl,h₁,h₂⟩

#print axioms ret_factor_homeo
end Positive
