import DengGramQuotient

/-! # The quotient form in the columns of a marked box

Compute the readout on the coordinate basis before specializing the box
and lattice to a chosen centre of the resolved sheet. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct InnerProductSpace
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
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
open Deng.BlockRead Deng.SatSingular Deng.SatSingular.GramTransition Deng.SatSingular.GramPolar
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 650000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

namespace BoxMarking.QuotColumns
variable {r h a} {n : ℕ} {A : Finset (Fin n)} {ρ s δ : ℝ} {φ : Cn n → P.O.ratPt}
  {m : r.BoxMarking h a φ A ρ s} {p : ℤ} {l : ℕ} (X : m.QuotColumns δ p l)
  {Z : SchFT ℂ} {E : Set Z.X} (T : GeneralSNC.Descent.System E k) (i : Z.ratPt) (z : Off E)
  {P₁ P₂ : Z.ratPt → Submodule ℂ (Cn k)} (f₀ : T.prolong P₁ ≤ T.prolong P₂)

/-- On a principal lift the gauged vector is evaluated at the original
point of the punctured box, not at a second chosen logarithm. -/
theorem readAt_basis (hδ : 0 < δ) (hle : δ ≤ ρ) {t : Cn n} (ht : t ∈ sncBox A δ) (j : Fin l) :
    X.readAt hδ hle t (Pi.single j 1) =
      (m.q (logBranch A t)).Q p (m.gaugeAt (logBranch A t) (X.v j t)) := by
  rw [readAt, ProjectedFrame.read_single]
  change (m.q _).Q p (m.gaugeAt _ (X.v j (logProjection A (logBranch A t)))) = _
  rw [logProjection_branch ht]

/-- Compute on a free quotient stalk. The image of the upper step is the
only filtration equality required: membership of every column of the lower
step is already part of the box frame. -/
theorem inner_stalk (hδ : 0 < δ) (hle : δ ≤ ρ) {t : Cn n} (ht : t ∈ sncBox A δ)
    (hi : z.val ∈ (T.chart i).U)
    (hn : ∀ c, ‖(T.chart i).meter z.val c‖ =
      hodgeNorm (m.q (logBranch A t)) (m.gaugeAt (logBranch A t) c))
    (hp : stepImage T i P₁ z.val = m.gauged (p+1) t)
    (B : Basis (Fin l) ((HolSheaf Z.ratPt) z.val) (subquotient f₀ z.val))
    (u : Fin l → (T.prolong P₂).mod z.val) (hb : ∀ j, B j = GradedFrame.project f₀ z.val (u j))
    (he : ∀ j, X.v j t = stepEval T i P₂ z.val (u j)) (v w : subquotient f₀ z.val) :
    let b₀ := basisEval (fibreEval z.val) B (fun j ↦ X.readAt hδ hle t (Pi.single j 1))
    gradeGram T f₀ z.property v w = (sg p : ℂ) * (r.markedModel h a m.u).h (b₀ v) (b₀ w) := by
  intro b₀
  refine inner_gradeRead T i z f₀ (m.q (logBranch A t)) (m.gaugeAt (logBranch A t))
    (p := p) hi hn ?_ B u hb ?_ b₀ ?_ v w
  · intro c
    rw [hp]
    exact m.mem_gauged (p+1) c
  · intro j
    rw [← he j]
    exact (m.mem_gauged p _).mp (X.mem t ht j)
  · intro j
    dsimp only [b₀]
    rw [basisEval_basis, X.readAt_basis hδ hle ht, he j]

#print axioms readAt_basis
#print axioms inner_stalk
end BoxMarking.QuotColumns


end SelectedFrame.Restriction
end Positive.Active
end
