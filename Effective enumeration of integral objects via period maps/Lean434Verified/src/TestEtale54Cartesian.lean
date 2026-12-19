import TestComponent53NormalRET

/-! # Retain the entire pullback of the normal return cover
The homeomorphism over T identifies the given pullback with the restriction
of the actual finite étale realization. Transport the *first* Spreads square
along the comparison of the second one, before forgetting to HasExtension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
open Q478.Res Q478.Res.Glue Q478.Cover Positive.Whole.Component52
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Etale54
variable {T O A : SchFT ℂ} [Smooth T.π]

theorem cartesian_of_normal_returns {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ}
    [IsSFT ρ] [IsQuasiProjective ρ] (hn : nnNormal Y) (g : T ⟶ O) (τ : A ⟶ O)
    [IsFinite τ.hom] [Etale τ.hom] (j : T.X ⟶ Y) [IsOpenImmersion j]
    [IsDominant j] (wj : j ≫ ρ = T.π) (hr : Returns g τ j wj) :
    ∃ (V : Scheme.{0}) (f : V ⟶ Y) (_ : IsFinite f) (_ : Etale f)
      (d : pullback g.hom τ.hom ⟶ V), IsPullback d (pullback.fst g.hom τ.hom) f j := by
  let N : SchFT ℂ := ⟨Y,ρ⟩
  let v : T ⟶ N := ⟨j,wj⟩
  have : IsQuasiProjective N.π := by change IsQuasiProjective ρ; infer_instance
  have : IsOpenImmersion v.hom := by change IsOpenImmersion j; infer_instance
  have : IsDominant v.hom := by change IsDominant j; infer_instance
  obtain ⟨E,t,p,hp,h,hh⟩ := normal_cover hn g τ j wj hr
  obtain ⟨B,q,d,hq,he,hd⟩ := normal_finite_covering hn v p hp
  let a := Etale50.Analytic.restrict v p q d hd
  obtain ⟨V,B',f,i,r,u,hf,het,s,z⟩ := Spreads.of_analytic v g q τ (a.trans h) (fun x ↦ hh (a x))
  have sq : IsPullback (z.isoPullback.inv ≫ i.hom) (z.isoPullback.inv ≫ r.hom) f.hom v.hom := by
    refine s.of_iso z.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp
  rw [z.isoPullback_inv_fst] at sq
  exact ⟨V.X,f.hom,hf,het,z.isoPullback.inv ≫ i.hom,sq⟩

#print axioms cartesian_of_normal_returns
end Positive.TheoremSix.Isolated.Etale54
end
