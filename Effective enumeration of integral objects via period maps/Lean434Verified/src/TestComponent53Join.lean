import TestComponent53Dominance
import TestSplit53Obstruction

/-! # Two equivalent ways to obstruct an equivariant principalization

The same ordinary smooth blowup ideal is retained in both directions. This
allows the model and arrow criteria to be used at the very same place. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre Q478.Cover OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open AtlasAction AtlasAction.ArithmeticStage
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S}
    [GroupoidLaws D] {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]
    [AlgebraicGeometry.IsReduced Z] [IsAffine Z]

/-- The arrow criterion for a fixed centre needs no choice of a morphism
    from an equivariant model. The stage criterion needs no product factor. -/
theorem stage_iff_product (A : AtlasAction D a z) {I : Z.IdealSheafData}
    (c : (I.comap z.smoothLocus.ι).IsCartier) :
    (∃ L : ArithmeticStage A, nnNormal L.X ∧ ∀ x ∈ closedPoints L.X,
      L.p x ∉ z.smoothLocus → ∃ t, (I.comap L.p).stalk x = Ideal.span {t}) ↔
    (∃ H : Z.IdealSheafData, (H.comap z.smoothLocus.ι).IsCartier ∧
      ∀ x ∈ closedPoints (pullback D.t ((I * H).π ≫ a) : Scheme.{0}),
        (pullback.snd D.t ((I * H).π ≫ a) ≫ (I * H).π) x ∉ z.smoothLocus →
        ∃ t, ((I * H).comap (actionPullbackMap D.t a (I * H).π rfl ≫ A.act)).stalk x = Ideal.span {t}) := by
  rw [← comparison_iff_product A c I.isBlowup_π]
  constructor
  · rintro ⟨L,hn,good⟩
    obtain ⟨k,hk⟩ := dominates_on_normal_stage L hn c good
    exact ⟨L,k,hn,hk⟩
  rintro ⟨L,k,hn,hk⟩
  have := IsProjective.isProper L.p
  have := LocallyOfFiniteType.isLocallyNoetherian (L.p ≫ z)
  have : AlgebraicGeometry.IsReduced L.X := by
    refine @isReduced_of_isReduced_stalk L.X fun x ↦ ?_
    have : IsDomain (L.X.presheaf.stalk x) := (hn x).1
    infer_instance
  exact ⟨L,hn,(cartier_on_normal_stage L hn c).mp
    (cartier_of_comparison L.dense c I.isBlowup_π hk)⟩

theorem blocked_iff_product (A : AtlasAction D a z) : BlockedBlowups A ↔ ProductObstruction A := by
  constructor
  · rintro ⟨sm,_,bad⟩
    refine ⟨sm,fun I H c s ch ↦ ?_⟩
    by_contra! good
    obtain ⟨L,hn,ok⟩ := (stage_iff_product A c).mpr ⟨H,ch,good⟩
    obtain ⟨x,hx,out,fail⟩ := bad I c s L hn
    obtain ⟨t,ht⟩ := ok x hx out
    exact fail t ht
  rintro ⟨sm,bad⟩
  obtain ⟨N,_,hn,_⟩ := (start A).normal_refinement
  refine ⟨sm,⟨N,hn⟩,fun I c s L hL ↦ ?_⟩
  by_contra! good
  obtain ⟨H,ch,ok⟩ := (stage_iff_product A c).mp ⟨L,hL,good⟩
  obtain ⟨x,hx,out,fail⟩ := bad I H c s ch
  obtain ⟨t,ht⟩ := ok x hx out
  exact fail t ht

#print axioms stage_iff_product
#print axioms blocked_iff_product
end Positive.Whole.Split53
end
