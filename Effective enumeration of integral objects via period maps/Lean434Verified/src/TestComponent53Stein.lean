import TestComponent53NormalCover
import PositiveRETNormalModel

/-! # Finite algebraic realization on a possibly disconnected normal support
The only appeal to smooth Riemann existence is on the resolution.  Keeping the
Stein factor, including its structure map from the smooth model, lets us test
étaleness separately; it is not inferred from finiteness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
open Q478.Res Q478.Res.Glue Q478.Cover
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Normal51
variable {X T : SchFT ℂ} [IsQuasiProjective X.π] [Smooth T.π]

/-- No connectedness, surjectivity, or torsor assumption on `f`. -/
theorem finite_stein (hn : nnNormal X.X) (j : T ⟶ X) [IsOpenImmersion j.hom]
    [IsDominant j.hom] {E : Type} [TopologicalSpace E] (f : E → X.ratPt) (h : FinCovering f) :
    ∃ (Y : SchFT ℂ) (r : Y ⟶ X) (A : SchFT ℂ) (p : A ⟶ Y)
      (e : resolvePull r f ≃ₜ A.ratPt) (B : SchFT ℂ) (v : A ⟶ B) (q : B ⟶ X)
      (d : B.ratPt ≃ₜ E), Smooth Y.π ∧ IsProper r.hom ∧ IntegralLLP r.hom ∧
      IsFinite p.hom ∧ Etale p.hom ∧ (∀ z, p.pt (e z) = z.val.1) ∧
      v ≫ q = p ≫ r ∧ IsFinite q.hom ∧ IsProper v.hom ∧ IntegralLLP v.hom ∧
      (∀ t, d (v.pt t) = (e.symm t).val.2) ∧ ∀ b, f (d b) = q.pt b := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have := LocallyOfFiniteType.isLocallyNoetherian T.π
  have := QuasiCompact.compactSpace_of_compactSpace T.π
  have : AlgebraicGeometry.IsNoetherian T.X := {}
  have hj := normal_open_llp hn j.hom
  have hs : Smooth (j.hom ≫ X.π) := by rw [j.over]; infer_instance
  let : Resolution := Resolution.assemblyStep
  obtain ⟨Y,r,i,hy,hr,hi,hd,he,_⟩ := positiveResolveRETModel X j.hom hs
  have := Smooth.isReduced Y.π
  have : IsDominant i := ⟨hd⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant i
  have hl := resolveLLP_of_comp i r.hom (he.symm ▸ hj)
  have := Covering.t2Space h.covering
  obtain ⟨A,p,e,hp,het,he'⟩ := LocalSystem.smooth_finite_covering (O := Y)
    (fun z : resolvePull r f ↦ z.val.1) (resolvePull_finite r f h)
  have hA : Smooth A.π := by rw [← p.over]; infer_instance
  have : IsProper (p ≫ r).hom := by change IsProper (p.hom ≫ r.hom); infer_instance
  obtain ⟨hu,hc⟩ := resolveRETSecond r hl f h e
  have hov (t : A.ratPt) : f (e.symm t).val.2 = (p ≫ r).pt t := by
    have eq : p.pt t = (e.symm t).val.1 := by simpa using he' (e.symm t)
    rw [SFT.pt_comp,eq]
    exact (e.symm t).property.symm
  obtain ⟨B,v,q,d,hv,hq,hpr,hll,hd',hb⟩ := ret_factor_homeo (p ≫ r) f h
    (fun t ↦ (e.symm t).val.2) hu hc hov
  exact ⟨Y,r,A,p,e,B,v,q,d,hy,hr,hl,hp,het,he',hv,hq,hpr,hll,hd',hb⟩

#print axioms finite_stein
end Positive.Whole.Component52
end
