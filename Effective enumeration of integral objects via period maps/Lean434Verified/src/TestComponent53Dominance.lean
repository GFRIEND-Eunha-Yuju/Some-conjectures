import TestComponent53Generator

/-! # Comparing two modifications without lifting any action to the smooth one -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 Component52
open AtlasAction AtlasAction.ArithmeticStage HypothesisCut
variable {S Z X M : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  [NumberField K] [GroupoidLaws D] [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]

open AlgebraicGeometry.Scheme.IdealSheafData IsolatedCentre
variable {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z] [IsAffineHom z]
  [AlgebraicGeometry.IsReduced Z] {σ : K →+* ℂ} {u : X ⟶ Z} {π : X ⟶ Sp ℂ} [IsSFT π]
  {α : X ⟶ D.U} {A : AtlasAction D a z} {C : AtlasAction D α π}

/-- Smoothness is only asked of the ordinary blowup. Normality and the action
are only asked of the second model. There is no map between the models in the input. -/
theorem reduce_on_normal_stage (e : z ≫ b = a ≫ D.p) (L : ArithmeticStage A)
    (hn : nnNormal L.X) {I : Z.IdealSheafData} (c : (I.comap z.smoothLocus.ι).IsCartier)
    (sm : Smooth (I.π ≫ z)) (h : ∀ x ∈ closedPoints L.X, L.p x ∉ z.smoothLocus →
      ∃ t, (I.comap L.p).stalk x = Ideal.span {t})
    (sz : IsPullback u π z (Sp.map σ)) (hu : (C.compBase (Sp.map σ)).Equivariant A u) :
    let p := pullback.snd I.π u
    IsProjective p ∧ Surjective p ∧ IsIso (p ∣_ π.smoothLocus) ∧
      Dense ((p ⁻¹ᵁ π.smoothLocus : (pullback I.π u).Opens) : Set (pullback I.π u : Scheme.{0})) ∧
      Smooth (p ≫ π) ∧ QuasiCompact (p ≫ π) ∧ (HasTargetSheet C p → HasAtlasCertificate D a z) := by
  have : IsAffine Z := isAffine_of_isAffineHom z
  have := LocallyOfFiniteType.isLocallyNoetherian z
  have : IsQuasiProjective z := IsQuasiProjective.of_affine _
  have := I.isBlowup_π.isProjective (fg I) z
  have := Positive.TheoremSix.Incidence49.blowup_isIso_on c
  have d : Dense ((I.π ⁻¹ᵁ z.smoothLocus : I.blowup.Opens) : Set I.blowup) :=
    lift_dense I.isBlowup_π z.dense_smoothLocus_of_perfectField
  obtain ⟨k,hk⟩ := dominates_on_normal_stage L hn c h
  have : Surjective I.π := by
    constructor
    intro x
    obtain ⟨y,hy⟩ := L.surj.1 x
    exact ⟨k y,show (k ≫ I.π) y = x by rw [hk,hy]⟩
  exact comparison_fibre e L hn sz hu d hk

/-- Quantifiers are important: the ideal may be chosen before the normal stage,
    and both are over the original field.  The empty-set escape is excluded below. -/
def BlockedBlowups {z : Z ⟶ Sp K} [LocallyOfFiniteType z] {a : Z ⟶ D.U}
    (A : AtlasAction D a z) : Prop :=
  (∃ I : Z.IdealSheafData, (I.comap z.smoothLocus.ι).IsCartier ∧ Smooth (I.π ≫ z)) ∧
    (∃ L : ArithmeticStage A, nnNormal L.X) ∧
    ∀ (I : Z.IdealSheafData), (I.comap z.smoothLocus.ι).IsCartier → Smooth (I.π ≫ z) →
      ∀ L : ArithmeticStage A, nnNormal L.X →
        ∃ x ∈ closedPoints L.X, L.p x ∉ z.smoothLocus ∧
          ∀ t, (I.comap L.p).stalk x ≠ Ideal.span {t}

#print axioms reduce_on_normal_stage
end Positive.Whole.Split53
end
