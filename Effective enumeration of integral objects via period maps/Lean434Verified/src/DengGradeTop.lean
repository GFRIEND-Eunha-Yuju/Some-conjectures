import DengVBAlgebraize

/-! # The final source of the resolved Higgs chain

At the last step the source is the step itself. Compose with the genuine
projection to its next quotient. The rank estimate just beyond the window
follows from the one-dimensional top, even in the presence of a plateau. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace Deng.AlgebraicBlocks.LocalArrow
variable {Z : SchFT ℂ} {B E T : ModSh.{0,0,0} (HolSheaf Z.ratPt)}

def precompose (t : LocalArrow E T) (f : B.Hom E) : LocalArrow B T where
  Index := t.Index
  U := t.U
  isOpen := t.isOpen
  cover := t.cover
  map i x := (t.map i x).comp (f x)
  hol i x hx s hs := t.hol i hx (f.regAt hs)
  overlap i j x hi hj := by rw [t.overlap i j x hi hj]

theorem precompose_glue (t : LocalArrow E T) (f : B.Hom E) (x : Z.ratPt) (u : B x) :
    (t.precompose f).glue x u = t.glue x (f x u) := by
  obtain ⟨i,hi⟩ := t.cover x
  rw [(t.precompose f).glue_eq i x hi,t.glue_eq i x hi]; rfl
end Deng.AlgebraicBlocks.LocalArrow
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096
namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
theorem rankBound_of_plateau {p q : ℤ} (he : I.m.rankAtCenter p = I.m.rankAtCenter q)
    (hb : I.RankBound p) : I.RankBound q := by
  have ht : ∀ᶠ t in 𝓝[I.box] 0, I.m.gauged q t ≤ I.m.gauged p t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have eq : I.m.gauged p t = I.m.gauged q t := I.m.correctedStep_eq _ he ht
    exact eq.ge
  unfold RankBound
  rw [← he]
  exact (Submodule.finrank_mono (limitSpan_mono_eventually ht)).trans hb

omit [IsOpenImmersion j.hom] in
theorem rankBound_above_line {p : ℤ} (hr : I.m.rankAtCenter p ≤ 1) (hb : I.RankBound p)
    {q : ℤ} (hpq : p ≤ q) : I.RankBound q := by
  refine I.rankBound_of_proper q fun hq _ => ?_
  have hl := I.rankAtCenter_anti hpq
  exact I.rankBound_of_plateau (by omega) hb
end GeneralChart

#print axioms GeneralChart.rankBound_of_plateau
#print axioms GeneralChart.rankBound_above_line
#print axioms Deng.AlgebraicBlocks.LocalArrow.precompose_glue
end SelectedFrame.Restriction
end Positive.Active
end
