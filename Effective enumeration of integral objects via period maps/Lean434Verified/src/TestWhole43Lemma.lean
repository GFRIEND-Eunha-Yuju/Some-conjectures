import TestWhole43Hodge

/-! §4.1 assembled on the groupoid of the full normalization. -/
noncomputable section
open Filter Set Topology Module AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Q478.Twelve Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedFrames
open Q478.Twelve.CentralPolarization Q478.Twelve.CentralVariation
open Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open Positive.TransportAdapter Positive.HodgeAdapter Positive.Active
open Positive.Active.PureFrameGrading Positive.Active.PureFrameTate
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u
namespace Positive.Whole43
variable {W V G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V}
  {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀}
  {J : ComplexAtlas R} {J₀ : ComplexAtlas R₀} {f : J.obj ⟶ J₀.obj}
section System
variable [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W] {M : Model V}
  [MulAction G (Flag M)] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}

/-- All clauses concern exactly the charts and transport of `F.descent`.
The last field tests the differential against the finite pullback of the
original representative, not against a separately supplied lift. -/
structure Polarized43 (F : Family G W L f) (H : Compatible b G F.U F.q) : Prop where
  finite : ∀ i, FiniteDimensional ℝ (RealFib G W F.U F.q i)
  polar : ∀ i x, Polarizes (form43 G b F.U F.q i) (grading43 H i x)
  real : ∀ i x p w, bar _ w ∈ (grading43 H i x).piece (2 * width M - p) ↔
    w ∈ (grading43 H i x).piece p
  pairing : ∀ i (v w : RealFib G W F.U F.q i),
    conj (form43 G b F.U F.q i (1 ⊗ₜ[ℝ] v) (1 ⊗ₜ[ℝ] w)) =
      form43 G b F.U F.q i (1 ⊗ₜ[ℝ] v) (1 ⊗ₜ[ℝ] w)
  arrows : ∀ i j (r : ↥(J.source ⁻¹' F.U i ∩ J.target ⁻¹' F.U j)),
    let a := move43 F.charts W i j r
    (∀ d w, a w ∈ (grading43 H j ⟨J.target r.val,r.property.2⟩).piece d ↔
      w ∈ (grading43 H i ⟨J.source r.val,r.property.1⟩).piece d) ∧
    (∀ v w, form43 G b F.U F.q j (a v) (a w) = form43 G b F.U F.q i v w)
  coordinates : ∀ i (x : F.U i),
    let a := coord43 G b F.U F.q i
    (∀ p, (flagsAt H i ⟨i,F.mem i⟩ x.val).fil p = ((grading43 H i x).step p).comap a.toLinearMap) ∧
    (∀ v w, (modelAt H i ⟨i,F.mem i⟩).h v w = form43 G b F.U F.q i (a v) (a w))
  smooth : ∀ i {n : ℕ} (c : Chart J.obj.ratPt (Cn n)),
    VariationOn (c.target ∩ c.symm ⁻¹' F.U i) (((L (f.pt i)).extend ∘ f.pt) ∘ c.symm)
      (flagsAt H i ⟨i,F.mem i⟩ ∘ c.symm)

theorem polarized43 (F : Family G W L f) (H : Compatible b G F.U F.q) : Polarized43 F H := by
  let := finiteDimensional_real b
  refine ⟨fun i => ?_, polarizes43 H, real43 H, form_real43 H, move_preserves43 H F.charts,
    fun i => analytic43 H i ⟨i,F.mem i⟩, ?_⟩
  · infer_instance
  · intro i n c
    have hv := chart_variation H i ⟨i,F.mem i⟩ (F.charts.ho i) (F.horizontal i) (F.immersion i) c
    rw [← F.eq i]
    exact hv
end System

open PeriodDomainInput
variable {D : Data W} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ] {hΓ : Γ ≤ realIsometries D.Q}
  (L : D.Lifts.{u} b Γ hΓ J₀.reduced)

/-- Compatibility is recovered from the actual input on the reduction. -/
theorem compatible43 :
    letI := D.flagAction b Γ hΓ
    ∀ F : Family Γ W (actual L) f, Compatible b Γ F.U F.q := by
  let := D.flagAction b Γ hΓ
  intro F
  apply of_pure (hΓ := hΓ)
  intro i x hx
  rw [F.eq, Function.comp_apply]
  exact selected_pure L _ _ (F.sub i hx)
end Positive.Whole43

namespace Positive.Whole
open Positive.Whole43
attribute [local instance] RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
  RealLocalLift.modV RealLocalLift.finV RealLocalLift.count
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  [GroupoidLaws D] [IsSFT (pullback.fst b D.p)] (e : π ≫ b = a ≫ D.p)
  [IsClosedImmersion (pullback.lift π a e)] (L : RealLocalLift.{u} (RelativeDiagonal.J₀ D b))

/-- The local system and variation are constructed on every given full
normalization; the comparison does not factor through a positive part. -/
theorem NormalModification.lemma41_43 [IsAffine Z] [LocallyOfFiniteType π]
    {A : AtlasAction D a π} (N : NormalModification A) :
    letI := L.datum.flagAction L.b L.Γ L.pres
    ∃ F : Family L.Γ L.W (actual L.charts) (N.wholeFibre43 e),
      Polarized43 F (compatible43 L.charts F) := by
  let := L.datum.flagAction L.b L.Γ L.pres
  obtain ⟨F⟩ := N.wholeFamily43 e L.cover
  exact ⟨F, polarized43 _ _⟩

/-- Full normalized action groupoid of a reduced saturated closed node in
an affine complex fibre, allowing dimension zero, disconnection and emptiness.
All analytic choices are downstream of the original real period-domain lifts. -/
theorem lemma41_of_node43 [IsAffine (pullback b D.p)] [AlgebraicGeometry.IsReduced Z]
    (hs : NodeSaturated D a π) :
    letI := L.datum.flagAction L.b L.Γ L.pres
    ∃ (_ : IsAffine Z) (_ : LocallyOfFiniteType π) (A : AtlasAction D a π)
      (N : NormalModification A), N.O = π.smoothLocus ∧ GroupoidLaws (N.complexGroupoid e) ∧
      ∃ F : Family L.Γ L.W (actual L.charts) (N.wholeFibre43 e),
        Polarized43 F (compatible43 L.charts F) := by
  have ha : IsAffine Z := isAffine_of_isAffineHom (pullback.lift π a e)
  have ht : LocallyOfFiniteType π := by
    rw [← pullback.lift_fst π a e]
    infer_instance
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨A⟩ := atlasAction_of_saturated D a π (by
    intro P x y h₁ h₂
    apply (cancel_mono (prod.lift π a)).mp
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd, h₁, h₂]) hs
  obtain ⟨N,hN⟩ := A.normal_modification
  exact ⟨ha,ht,A,N,hN,N.complexGroupoid_laws e,N.lemma41_43 e L⟩
end Positive.Whole
#print axioms Positive.Whole43.compatible43
#print axioms Positive.Whole43.polarized43
#print axioms Positive.Whole.NormalModification.lemma41_43
#print axioms Positive.Whole.lemma41_of_node43
