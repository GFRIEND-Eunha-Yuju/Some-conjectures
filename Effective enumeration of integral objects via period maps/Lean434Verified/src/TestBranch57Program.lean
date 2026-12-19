import TestBranch57Atlas
import TestDescent56Program

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Positive.TheoremSix.Descent56
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut Isolated.Normal50
open Positive.Point57 Q478.Discrepancy56 OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Geo

/-- The two alternatives in Theorem 6.1. No condition about covers, ranks,
Euler characteristics or descent has been put into the promise. -/
def isolatedOrKlt {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop :=
  letI : IsSFT J.reduced.obj.π := J.reduced.objFT
  isolatedLocus J ∨ ∃ hn : nnNormal J.reduced.obj.X, ComponentKlt J.reduced.obj.π hn

/-- The putative geometric obstruction, not an input to the algorithm.
The same connected normal affine base must satisfy the all-model klt test. -/
def BadModel : Prop :=
  ∃ (B : ComplexVariety) (_ : IsAffine B.scheme) (hB : B.IsNormal), ZeroKlt B hB ∧
    ∃ (Y : BirationalModel B) (z : B.scheme),
      letI := B.integral
      IsClosed ({z} : Set B.scheme) ∧ genericPoint B.scheme ≠ z ∧
      Smooth Y.variety.structural ∧ PointFibre Y z ∧ JumpLoss hB Y z

/-- Passage to a component does not discard the klt test on other models. -/
theorem badModel_of_loss {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] [IsAffine X]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    (hn : nnNormal X) (hk : ComponentKlt π hn) (x : π.An (Sp.pt (RingHom.id ℂ)))
    (h : ComponentLoss (P := P) π hn p x) : BadModel := by
  let C := component π hn x.val.support
  obtain ⟨_,_,_,ci,_,_,_,_⟩ := component_spec π hn x.val.support
  obtain ⟨hc,hft,haf,mem,hcl,hg,Y,_,_,_,_,_,sm,snc,loss⟩ := h
  let B := baseVariety (C.ι ≫ π) (Active.nnNormal_of_open C.ι hn)
  exact ⟨B,haf,base_normal _ (Active.nnNormal_of_open C.ι hn),hk C ci hc hft,Y,
    (liftPoint C x mem).val.support,hcl,hg,sm,snc,loss⟩

theorem real_or_badModel {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]
    (hn : nnNormal J.reduced.obj.X)
    (hk : letI : IsSFT J.reduced.obj.π := J.reduced.objFT; ComponentKlt J.reduced.obj.π hn)
    (h : SevenPeriod J) : Nonempty (RealLocalLift.{0} J) ∨ BadModel := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  cases h with
  | @resolved I i oi P p V _ _ _ W _ _ H β Γ _ hΓ period hp hd hf ha hl =>
    by_cases good : ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L
    · obtain ⟨L,_⟩ := good
      exact Or.inl ⟨{W := W, V := V, b := β, datum := H, Γ := Γ, pres := hΓ, charts := L}⟩
    obtain ⟨x,_,_,loss⟩ := atlas_loss hn hk hp hd hf ha hl good
    exact Or.inr (badModel_of_loss hn hk x loss)

/-- A failure of the original uniform machine would produce a counterexample
on a smooth modification of a genuinely klt affine variety. -/
theorem program_or_badModel {g : PlaceRaw.Input →. Reply} (hg : EnumeratesWithCertificates.{u,v} g) :
    EnumeratesAfterResolution.{u,v} g isolatedOrKlt ∨ BadModel := by
  by_cases bad : BadModel
  · exact Or.inr bad
  left
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,hp,hcase⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  apply hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
  rcases hcase with dim | ⟨hn,hc⟩
  · exact isolated_chart_condition T h.generic ρ dim hp
  · have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U :=
      ChartFiniteType.fiber_affine T _
    obtain ⟨L⟩ := (real_or_badModel hn hc hp).resolve_right bad
    exact condition_of_local_lift ρ L

/-- The disjunction is a reduction, not the unconditional Theorem 6.1. -/
theorem enumeration_or_badModel (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,0} g (fun _ => True) ∧
      EnumeratesAfterResolution.{u,v} g isolatedOrQuotient ∧
      (EnumeratesAfterResolution.{u,v} g isolatedOrKlt ∨ BadModel) := by
  obtain ⟨g,hg,hc,he,hl,hq⟩ := enumeration.{u,v} h
  exact ⟨g,hg,hc,he,hl,hq,program_or_badModel he⟩

#print axioms isolatedOrKlt
#print axioms BadModel
#print axioms badModel_of_loss
#print axioms real_or_badModel
#print axioms program_or_badModel
#print axioms enumeration_or_badModel
end Positive.TheoremSix.Descent56
