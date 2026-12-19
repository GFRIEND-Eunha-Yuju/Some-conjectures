import TestComponent52Positive

/-! # From return on the normalization to a single finite étale extension problem

The cover to be extended here has no atlas action in its specification.
We construct the action on the original fibre product and descend through
the clopen inclusion; this suffices even for a disconnected model. -/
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

/-- No prescribed extension on unrelated components, no equivariance
obligation, and no claim that a map of the open extends to the boundary. -/
def HasExtension (g : T ⟶ O) (τ : A ⟶ O) (j : T.X ⟶ Y) : Prop :=
  ∃ (V : Scheme.{0}) (f : V ⟶ Y), IsFinite f ∧ Etale f ∧
    ∃ d : pullback g.hom τ.hom ⟶ V, IsOpenImmersion d ∧ d ≫ f = pullback.fst g.hom τ.hom ≫ j

/-- All data for the remaining extension step are obtained from the original
period hypothesis, with finite fibres required only before resolution. -/
theorem extension_problem [GroupoidLaws D] [IsAffine R.U]
    [IsAffine X] [AlgebraicGeometry.IsReduced X] [IsSFT π]
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    (P : RelativeScalarAtlas D b J) (C : AtlasAction D a π)
    (pos : 0 < topologicalKrullDim X) (hd : topologicalKrullDim X ≤ 2)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (p : M ⟶ X) [IsIso (p ∣_ π.smoothLocus)]
    [Smooth (p ≫ π)] [QuasiCompact (p ≫ π)] :
    ∃ (U : M.Opens) (_ : IsClosedImmersion U.ι) (T O A : SchFT ℂ)
      (g : T ⟶ O) (τ : A ⟶ O) (j : T.X ⟶ U.toScheme) (wj : j ≫ U.ι ≫ p ≫ π = T.π),
      IsAffine T.X ∧ Smooth T.π ∧ IsAffine O.X ∧ Smooth O.π ∧
      IsOpenImmersion j ∧ IsDominant j ∧ IsFinite g.hom ∧ Etale g.hom ∧ Surjective g.hom ∧
      IsFinite τ.hom ∧ Etale τ.hom ∧ Surjective τ.hom ∧ OpenTarget A ∧ Returns g τ j wj ∧
      (HasExtension g τ j → HasTargetSheet C p) := by
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨N,hN⟩ := C.normal_modification
  obtain ⟨B⟩ := N.exists_isolatedChart e P pos
  have := N.finite
  let k := B.C.e.hom ≫ N.O.ι.fromNormalization
  have hk : k ≫ π = B.C.complex.obj.π := by
    unfold k; rw [Category.assoc]; exact B.C.e.over
  have : IsFinite k := by unfold k; infer_instance
  have hdO : topologicalKrullDim B.immersed.patch.O.X ≤ 2 :=
    (patch_dim B.Q).trans (k.dim_le_of_locallyQuasiFinite.trans hd)
  obtain ⟨E,eqv,hi,hπ,hr,inv⟩ := Split52.isolatedChart_action N e P B hN
  obtain ⟨U,hU,j,q,hj,dj,hq,_,wq,fac⟩ := smooth_support (p := p) B.Q.v k hk hr
  let ρ := U.ι ≫ p ≫ π
  have : Smooth ρ := by unfold ρ; infer_instance
  have wj : j ≫ ρ = B.Q.T.π := by
    unfold ρ; rw [← Category.assoc U.ι,← Category.assoc,← Category.assoc,Category.assoc j U.ι p,fac]
    exact hπ
  obtain ⟨A,τ,hf,he,hs,ht,ret⟩ := positive_on_support dim hp B.immersed hdO q wq j wj hq
  refine ⟨U,hU,B.Q.T,B.Q.O,A,B.Q.g,τ,j,wj,B.Q.affT,B.Q.smT,B.Q.aff,B.Q.sm,hj,dj,
    B.Q.fin,B.Q.et,B.Q.onto,hf,he,hs,ht,ret,?_⟩
  rintro ⟨V,f,hf,he,d,hd,wd⟩
  refine target_of_extension hπ E eqv B.Q.g inv τ ht (f ≫ U.ι) d ?_
  rw [Category.assoc,← Category.assoc d f,wd,Category.assoc,fac]

#print axioms extension_problem
end Positive.Whole.Component52
end
