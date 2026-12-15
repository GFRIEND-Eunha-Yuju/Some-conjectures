import PositiveRETFactorHomeo
import PositiveResolveRETModelFull
open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_normal_model (X : SchFT ℂ) [IsQuasiProjective X.π]
    {U : Scheme.{0}} (g : U ⟶ X.X) [IsOpenImmersion g] (hs : Smooth (g ≫ X.π))
    (hg : IntegralLLP g) {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    (f : E → X.pt s) (h : FinCovering f) :
    ∃ (Y : SchFT ℂ) (r : Y ⟶ X) (T : SchFT ℂ) (p : T ⟶ Y)
      (e : resolvePull r f ≃ₜ T.pt s) (B : SchFT ℂ) (v : T ⟶ B) (q : B ⟶ X)
      (d : B.pt s ≃ₜ E), Smooth Y.π ∧ IsProper r.hom ∧ IntegralLLP r.hom ∧
      IsFinite p.hom ∧ Etale p.hom ∧ (∀ z, p.pt (e z) = z.val.1) ∧
      v ≫ q = p ≫ r ∧ IsFinite q.hom ∧ IsProper v.hom ∧ IntegralLLP v.hom ∧
      (∀ t, d (v.pt t) = (e.symm t).val.2) ∧ ∀ b, f (d b) = q.pt b := by
  obtain ⟨Y,r,j,T,p,e,hy,hr,hl,_,_,_,_,hp,het,hpr,he,ht⟩ :=
    resolveRETModelFull X g hs hg f h
  have hT : Smooth T.π := by rw [← p.over]; infer_instance
  have hq : IsProper (p ≫ r).hom := hpr
  obtain ⟨hu,hc⟩ := resolveRETSecond r hl f h e
  obtain ⟨B,v,q,d,hv,hfin,hprop,hllp,hd,hb⟩ := ret_factor_homeo (p ≫ r) f h
    (fun t => (e.symm t).val.2) hu hc (fun t => (ht t).symm)
  exact ⟨Y,r,T,p,e,B,v,q,d,hy,hr,hl,hp,het,he,hv,hfin,hprop,hllp,hd,hb⟩

#print axioms ret_normal_model
end Positive
