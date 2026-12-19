import TestComponent53SteinOpen
import TestEtale53Scheme

/-! # Riemann existence over the normal support of a dense smooth window
Use the actual finite Stein factor. Its comparison over the resolution proves
universal openness of both the map and its diagonal, and hence étaleness.
The last theorem applies this to the *given* return cover without a realization
hypothesis or an assumption on the exceptional fibres. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
open Q478.Res Q478.Res.Glue Q478.Cover Positive.TheoremSix.Etale53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
variable {X T O A : SchFT ℂ} [Smooth T.π]

theorem normal_finite_covering [IsQuasiProjective X.π] (hn : nnNormal X.X)
    (j : T ⟶ X) [IsOpenImmersion j.hom] [IsDominant j.hom]
    {E : Type} [TopologicalSpace E] (f : E → X.ratPt) (h : FinCovering f) :
    ∃ (B : SchFT ℂ) (q : B ⟶ X) (d : E ≃ₜ B.ratPt), IsFinite q.hom ∧ Etale q.hom ∧
      ∀ z, q.pt (d z) = f z := by
  obtain ⟨Y,r,A,p,e,B,v,q,d,hy,hr,hl,hp,het,he,hv,hq,hpr,hll,hd,hb⟩ := finite_stein hn j f h
  have hA : Smooth A.π := by rw [← p.over]; infer_instance
  have hnB := normal_stein_target v hll
  obtain ⟨ho,hdg⟩ := stein_open r hl p f e v q d he hv hd hb
  refine ⟨B,q,d.symm,hq,etale_of_open_diagonal hn hnB q ho hdg,?_⟩
  intro z
  rw [← hb,d.apply_symm_apply]

theorem extension_of_normal_returns {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ}
    [IsSFT ρ] [IsQuasiProjective ρ] (hn : nnNormal Y) (g : T ⟶ O) (τ : A ⟶ O)
    [IsFinite τ.hom] [Etale τ.hom] (j : T.X ⟶ Y) [IsOpenImmersion j]
    [IsDominant j] (wj : j ≫ ρ = T.π) (hr : Returns g τ j wj) : HasExtension g τ j := by
  let N : SchFT ℂ := ⟨Y,ρ⟩
  let v : T ⟶ N := ⟨j,wj⟩
  have : IsQuasiProjective N.π := by change IsQuasiProjective ρ; infer_instance
  have : IsOpenImmersion v.hom := by change IsOpenImmersion j; infer_instance
  have : IsDominant v.hom := by change IsDominant j; infer_instance
  obtain ⟨E,t,p,hp,finish⟩ := normal_cover_problem hn g τ j wj hr
  obtain ⟨B,q,d,hq,he,hd⟩ := normal_finite_covering hn v p hp
  exact finish B q hq he d hd

#print axioms normal_finite_covering
#print axioms extension_of_normal_returns
end Positive.Whole.Component52
end
