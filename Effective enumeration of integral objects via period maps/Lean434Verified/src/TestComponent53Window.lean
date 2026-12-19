import TestComponent53Support
import TestComponent52Extension

/-! # A failed target on any smooth model forces a separated window on this node -/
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

/-- The defect is on the given atlas, and cannot be supported on a surface.
We keep the dimension upper bound of the actual node, not just the ambient one. -/
def FailedWindow (J : ComplexAtlas R) (n : WithBot ℕ∞) : Prop :=
  ∃ P : ImmersedPatch J, 2 < topologicalKrullDim P.patch.O.X ∧
    topologicalKrullDim P.patch.O.X ≤ n ∧ PatchObstruction P

theorem FailedWindow.higher {n : WithBot ℕ∞} (h : FailedWindow J n) :
    SelectedFrame.Restriction.HigherMovingSeparation := by
  obtain ⟨_,_,_,bad⟩ := h
  exact bad.higher

theorem sheet_or_failed_window [GroupoidLaws D] [IsAffine R.U]
    [IsAffine X] [AlgebraicGeometry.IsReduced X] [IsSFT π]
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    (P : RelativeScalarAtlas D b J) (C : AtlasAction D a π)
    (pos : 0 < topologicalKrullDim X)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (p : M ⟶ X) [IsIso (p ∣_ π.smoothLocus)]
    [Smooth (p ≫ π)] [QuasiCompact (p ≫ π)] [IsProjective p] :
    HasTargetSheet C p ∨ FailedWindow J (topologicalKrullDim X) := by
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨N,hN⟩ := C.normal_modification
  obtain ⟨B⟩ := N.exists_isolatedChart e P pos
  have := N.finite
  let k := B.C.e.hom ≫ N.O.ι.fromNormalization
  have hk : k ≫ π = B.C.complex.obj.π := by
    unfold k; rw [Category.assoc]; exact B.C.e.over
  have : IsFinite k := by unfold k; infer_instance
  have hdO : topologicalKrullDim B.immersed.patch.O.X ≤ topologicalKrullDim X :=
    (patch_dim B.Q).trans k.dim_le_of_locallyQuasiFinite
  obtain ⟨E,eqv,hi,hπ,hr,inv⟩ := Split52.isolatedChart_action N e P B hN
  obtain ⟨U,hU,j,q,hj,dj,hq,_,wq,fac⟩ := smooth_support (p := p) B.Q.v k hk hr
  let ρ := U.ι ≫ p ≫ π
  have : Smooth ρ := by unfold ρ; infer_instance
  have wj : j ≫ ρ = B.Q.T.π := by
    unfold ρ; rw [← Category.assoc U.ι,← Category.assoc,← Category.assoc,Category.assoc j U.ι p,fac]
    exact hπ
  have := IsProjective.isProper p
  have : IsSeparated ρ := by unfold ρ; infer_instance
  have : IsSFT ρ := {}
  by_cases bad : FailedWindow J (topologicalKrullDim X)
  · exact Or.inr bad
  left
  have good : ∃ (A : SchFT ℂ) (τ : A ⟶ B.Q.O), IsFinite τ.hom ∧ Etale τ.hom ∧
      Surjective τ.hom ∧ OpenTarget A ∧ Returns B.Q.g τ j wj := by
    rcases support_or_failure dim hp B.immersed q wq j wj hq with fail | ok
    · by_cases hd : topologicalKrullDim B.immersed.patch.O.X ≤ 2
      · exact positive_on_support dim hp B.immersed hd q wq j wj hq
      exact False.elim (bad ⟨B.immersed,lt_of_not_ge hd,hdO,fail⟩)
    exact ok
  obtain ⟨A,τ,hf,he,hs,ht,ret⟩ := good
  obtain ⟨V,f,hf,he,d,hd,wd⟩ := extend_of_returns B.Q.g τ j wj ret
  refine target_of_extension hπ E eqv B.Q.g inv τ ht (f ≫ U.ι) d ?_
  rw [Category.assoc,← Category.assoc d f,wd,Category.assoc,fac]

#print axioms FailedWindow.higher
#print axioms sheet_or_failed_window
end Positive.Whole.Component52
end
