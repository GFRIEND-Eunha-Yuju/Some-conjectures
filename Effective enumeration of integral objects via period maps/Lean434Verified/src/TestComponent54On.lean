import TestComponent54Open

/-! # Positive sheet on a normal modification mapping to a smooth ambient test
Only an isomorphism over the prescribed dense saturated open is used.
Neither smoothness of the modification nor equivariance or dominance of
its map into the ambient test is needed. The only alternative is a
higher-dimensional obstruction attached to this very chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Whole.Seven44
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Normal46 AtlasAction.ArithmeticStage
attribute [local instance] NormalModification.qc FinitePatch.inc FinitePatch.et FinitePatch.onto
  FinitePatch.fin FinitePatch.sm FinitePatch.smT FinitePatch.aff FinitePatch.affT
variable {S X M Y : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {T O A : SchFT ℂ}
  {π : X ⟶ Sp ℂ} {a : X ⟶ D.U} {p : M ⟶ X}

open scoped ENat

theorem sheet_on_or_failure [GroupoidLaws D] [IsAffine R.U]
    [IsAffine X] [AlgebraicGeometry.IsReduced X] [IsSFT π]
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    (P : RelativeScalarAtlas D b J) (C : AtlasAction D a π)
    (pos : 0 < topologicalKrullDim X)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J)
    (O : X.Opens) (sub : O ≤ π.smoothLocus) (ds : Dense (O : Set X)) (sat : C.Saturated O)
    (p : M ⟶ X) [IsIso (p ∣_ O)]
    [IsProjective p] (hn : nnNormal M)
    {σ : Y ⟶ Sp ℂ} [Smooth σ] (f : Y ⟶ J.obj.X) (wf : f ≫ J.obj.π = σ)
    (m : M ⟶ Y) (wm : m ≫ σ = p ≫ π) (eq : m ≫ f ≫ P.u = p ≫ a) :
    HasTargetSheet C p ∨ FailedWindow J (topologicalKrullDim X) := by
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨N,hN⟩ := normalization_on C O sub ds sat
  subst O
  obtain ⟨B⟩ := N.exists_isolatedChart e P pos
  have := N.finite
  let k := B.C.e.hom ≫ N.O.ι.fromNormalization
  have hk : k ≫ π = B.C.complex.obj.π := by
    unfold k; rw [Category.assoc]; exact B.C.e.over
  have : IsFinite k := by unfold k; infer_instance
  have hdO : topologicalKrullDim B.immersed.patch.O.X ≤ topologicalKrullDim X :=
    (patch_dim B.Q).trans k.dim_le_of_locallyQuasiFinite
  obtain ⟨E,eqv,hi,hπ,hr,inv⟩ := Split52.isolatedChart_on N e P B
  have := IsProjective.isProper p
  have : IsSFT (p ≫ π) := {}
  obtain ⟨U,hU,j,q,hj,dj,hq,_,wq,fac⟩ := normal_support_on (O := N.O) (p := p) hn B.Q.v k hk hr
  let ρ := U.ι ≫ p ≫ π
  have : IsSFT ρ := {}
  have := IsProjective.isQuasiProjective p
  obtain ⟨_,ha⟩ := IsProjective.exists_isAmple p
  have : IsQuasiProjective ρ := (ha.pull_affine U.ι).isQuasiProjective ρ
  have wj : j ≫ ρ = B.Q.T.π := by
    unfold ρ; rw [← Category.assoc U.ι,← Category.assoc,← Category.assoc,Category.assoc j U.ι p,fac]
    exact hπ
  have w : (U.ι ≫ m) ≫ σ = ρ := by rw [Category.assoc,wm]
  have sq : j ≫ (U.ι ≫ m) ≫ f = (B.Q.v ≫ B.f).hom := by
    apply P.base.hom_ext
    · change (j ≫ (U.ι ≫ m) ≫ f) ≫ J.obj.π = (B.Q.v ≫ B.f).hom ≫ J.obj.π
      rw [Category.assoc,Category.assoc,wf,w,wj,(B.Q.v ≫ B.f).over]
    · change (j ≫ (U.ι ≫ m) ≫ f) ≫ P.u = (B.Q.v.hom ≫ B.f.hom) ≫ P.u
      rw [Category.assoc,Category.assoc,Category.assoc,eq,Category.assoc B.Q.v.hom,B.objects]
      simpa only [k,Category.assoc] using congrArg (· ≫ a) fac
  rcases returns_from_ambient dim hp B.immersed j wj f wf (U.ι ≫ m) w sq with
    ⟨hd,fail⟩ | ⟨A,τ,hf,he,hs,ht,ret⟩
  · exact Or.inr ⟨B.immersed,hd,hdO,fail⟩
  left
  obtain ⟨V,t,hft,het,d,hd,wd⟩ :=
    extension_of_normal_returns (nnNormal_of_open U.ι hn) B.Q.g τ j wj ret
  refine target_of_extension hπ E eqv B.Q.g inv τ ht (t ≫ U.ι) d ?_
  rw [Category.assoc,← Category.assoc d t,wd,Category.assoc,fac]

#print axioms sheet_on_or_failure
end Positive.Whole.Component52
end
