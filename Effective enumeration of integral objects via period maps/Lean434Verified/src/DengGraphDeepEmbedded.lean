import DengGraphMarkedLast
import DengGraphSaturatedModel

/-! # A saturated marked line and its last contractions on one deep cover

The last order is intrinsic: it is unchanged by every nowhere-vanishing
marking and every local unit, and is attained by one actual ordered word.
All statements about the joint kernel here concern the punctured fibres.
The comparison to an algebraic kernel is a separate question.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Deng.GraphReadChart Deng.TensorGrading ImmersedPolarized Q478.Twelve.PolarizedDifferential
open scoped Deng.FilteredReadings
open PolyDisc Metric LocalFrames

section SameSheet
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {start : FiniteImage (F.C.loopGroup r.b)}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "Ω" => Off Δ
local notation "H₀" => r.readingHiggs h T.B n

theorem GraphDeepChoice.embedded (Q : r.GraphDeepChoice h W n start T) :
    r.GradeEmbedded h W T.B n (T.B.μ.hom.lineMap D) :=
  Q.frames.embedded r h W T.B

/-- Nonzero at one point, and zero on every longer word at every point.
The quantifiers over changes of frame come after choosing a single witness. -/
theorem GraphReduction.last_word (Q : r.GraphReduction h W n start T) :
    ∃! j : ℕ, j ≤ r.graphP₀ h n ∧ j ≤ l ∧
      (∃ (x : 𝓟) (s : List (Tg x.val.val)), s.length = j ∧
        ∀ (g : Ω → ℂ), (∀ y, g y ≠ 0) → ∀ t : (HolSheaf T.B.Z.ratPt).Rawˣ,
          (s.map ((H₀) x)).prod (r.gradeMarked h T.B n g t.val x) ≠ 0) ∧
      (∀ (x : 𝓟) (u : Tg x.val.val),
        r.markedSpan h T.B n j x ≤ LinearMap.ker ((H₀) x u)) ∧
      (∀ i, j < i → ∀ x : 𝓟, r.markedSpan h T.B n i x = ⊥) := by
  obtain ⟨k,hk,⟨x,hx⟩,hu,hz⟩ := r.exists_marked_last h T.B n
  have hw : ∃ s : List (Tg x.val.val), s.length = k ∧ r.markedIterate h T.B n x s ≠ 0 := by
    by_contra! hc
    apply hx
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro z ⟨t,ht,rfl⟩
    exact (Submodule.mem_bot ℂ).mpr (hc t ht)
  obtain ⟨s,hs,hne⟩ := hw
  refine ⟨k,⟨hk,hk.trans Q.length,⟨x,s,hs,fun g hg t ↦
    (r.gradeMarked_iterate_ne_iff h T.B n hg t x s).mpr hne⟩,hu,hz⟩,?_⟩
  rintro j ⟨-, -, ⟨y,t,ht,htn⟩, -, hz'⟩
  rcases lt_trichotomy j k with hlt|he|hgt
  · exact (hx (hz' _ hlt x)).elim
  · exact he
  · have hm : r.markedIterate h T.B n y t ∈ r.markedSpan h T.B n j y :=
      Submodule.subset_span ⟨t,ht,rfl⟩
    rw [hz j hgt y,Submodule.mem_bot] at hm
    have hg : ∀ _ : Ω, (1 : ℂ) ≠ 0 := fun _ ↦ one_ne_zero
    exact ((r.gradeMarked_iterate_ne_iff h T.B n hg 1 y t).mp (htn _ hg 1) hm).elim

end SameSheet

/-- A conclusion on the selected cover, not a condition on all possible covers. -/
def DeepEmbedded (n : ℕ) (start : FiniteImage (F.C.loopGroup r.b))
    {A : W.T.X.Line} {k l : ℕ} (T : r.Twisted W (A^k) l) : Prop :=
  let N := (T.B.μ.hom.lineMap A)^k
  let E := boundaryLine T.B.boundary.divisor
  r.GraphReduction h W n start T ∧ r.GradeEmbedded h W T.B n N ∧
    Big N ∧ Big (N / E^l) ∧ Big (N / E^l / E)

section Extract
variable {r h W}
theorem GraphDeepChoice.deepEmbedded {n l k : ℕ} {A : W.T.X.Line}
    {start : FiniteImage (F.C.loopGroup r.b)} {T : r.Twisted W (A^k) l}
    (Q : r.GraphDeepChoice h W n start T) : r.DeepEmbedded h W n start T := by
  obtain ⟨hf,hb⟩ := Q.pullback
  exact ⟨Q.toGraphReduction,hf.embedded r h W T.B,hb⟩

end Extract

theorem deepEmbedded_curve (hg : RationalBaseEstimate h W) (hc : topologicalKrullDim P.O.X = 1) :
    ∃ (d : ℕ) (A : W.T.X.Line), 0 < d ∧ BalancedPower h W d A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → Even (d*k) → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
          r.DeepEmbedded h W (d*k) start T := by
  obtain ⟨d,A,hd,ha,hb,H⟩ := r.graphDeep_curve h W hg hc
  refine ⟨d,A,hd,ha,hb,fun k hk he start ↦ ?_⟩
  obtain ⟨T,Q⟩ := H k hk he start
  exact ⟨T,Q.deepEmbedded⟩

variable {e : ℕ} {a : Cn e ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}

theorem deepEmbedded_unipotent_curve (hu : r.UnipotentBaseBoxes h a W)
    (hc : topologicalKrullDim P.O.X = 1) :
    ∃ A : W.T.X.Line, BalancedPower h W 1 A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W (A^(2*k)) (r.graphTensorWeight h (2*k)),
          r.DeepEmbedded h W (2*k) start T := by
  obtain ⟨A,ha,hb,H⟩ := r.graphDeep_unipotent_curve h W hu hc
  refine ⟨A,ha,hb,fun k hk start ↦ ?_⟩
  obtain ⟨T,Q⟩ := H k hk start
  exact ⟨T,Q.deepEmbedded⟩

open Deng.SmoothMetric Deng.SatSingular

theorem deepEmbedded_smooth {d : ℕ} {A : W.T.X.Line} {η : Form W.T.ratPt}
    (hs : SmoothMarked h W d A η) (hd : 0 < d) (k : ℕ) (hk : 0 < k)
    (he : Even (d*k)) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
      r.GraphReduction h W (d*k) start T ∧
      (r.GraphBoundary h W T.B → r.DeepEmbedded h W (d*k) start T) := by
  obtain ⟨T,Q,H⟩ := (r.graphDeep_smooth h W hs hd).2.2 k hk he start
  exact ⟨T,Q,fun hB ↦ (H hB).deepEmbedded⟩

end SelectedFrame.Restriction
end Positive.Active
end
