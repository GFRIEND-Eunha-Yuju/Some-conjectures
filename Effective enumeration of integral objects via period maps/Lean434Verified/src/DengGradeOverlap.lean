import DengGradeZone
import DengGradeResidue

/-! # Ordinary change of quotient coordinates for the actual marked charts

The graded pieces can have rank zero. All subspace identifications used
below are on the interior, where they follow from the chart construction. -/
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
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096
open Deng.BlockRead

namespace GeneralChart
variable {r h a D} {x x' y : D.Z.ratPt} (I : r.GeneralChart h a D x) (K : r.GeneralChart h a D x')

omit [IsOpenImmersion j.hom] in
theorem plot_agrees (hi : y ∈ I.C.patch) (hk : y ∈ K.C.patch) (hy : y.val.support ∉ Δ) :
    I.plot (I.t y) = K.plot (K.t y) := by
  let u := crossingOpen D I.ι I.C (I.t y)
  have he : D.w.pt u = y := (I.at_off hi hy).2
  have h₁ := I.on_open u (by rw [he]; exact hi)
  have h₂ := K.on_open u (by rw [he]; exact hk)
  rw [he] at h₁ h₂
  exact h₁.trans h₂.symm
omit [IsOpenImmersion j.hom] in
/-- Cancel the common anchoring before instantiating the chart indices. -/
theorem basis_cancel (v : Cn k) :
    (I.patch.basis y).symm (K.patch.basis y v) =
      (I.m.generalFrame (I.t y)).symm (K.m.generalFrame (K.t y) v) :=
  congrArg (I.m.generalFrame (I.t y)).symm (a.apply_symm_apply (K.m.generalFrame (K.t y) v))
end GeneralChart

namespace ChartLift
variable {r h D} {x x' y : D.Z.ratPt} {p : ℤ} {b₁ l b₂ d : ℕ}
    (C : r.ChartLift h D x p b₁ l) (K : r.ChartLift h D x' p b₂ d)

/-- Transfer equality of the interior ambient vectors to coordinates in
one common anchored fibre, before making any projections. -/
theorem vec_change (hi : y ∈ (I₀ x).C.patch) (hk : y ∈ (I₀ x').C.patch)
    (hy : y.val.support ∉ Δ)
    (B : Basis (Fin l) ((HolSheaf D.Z.ratPt) y) (r.generalGrade h D p y))
    (hB : ∀ j, B j = C.A.column j y) (u : Fin d) :
    (∑ v, fibreEval y (B.repr (K.A.column u y) v) • C.vec v y) -
      ((I₀ x).m.generalFrame ((I₀ x).t y)).symm
        ((I₀ x').m.generalFrame ((I₀ x').t y) (K.vec u y)) ∈
      stepImage (𝒜) x (r.generalFibreStep h D (p+1)) y := by
  rw [← (I₀ x).basis_cancel (I₀ x') (y := y) (K.vec u y)]
  exact residue_change (𝒜) (i := x) (j := x') (x := y)
    (P := r.generalFibreStep h D (p+1)) (Q := r.generalFibreStep h D p)
    hi hk hy (r.generalFlag_succ h D p) C.A K.A B hB u

/-- The two ordinary congruences required by logarithmic matrix descent
are both instances of this formula, with adjacent values of `p`. -/
theorem quotient_change {δ ε : ℝ} (hle : δ ≤ (I₀ x).C.radius) (hf : C.Fits δ)
    (hle' : ε ≤ (I₀ x').C.radius) (hf' : K.Fits ε)
    (hi : y ∈ (I₀ x).zone δ) (hk : y ∈ (I₀ x').zone ε) (hy : y.val.support ∉ Δ)
    (B : Basis (Fin l) ((HolSheaf D.Z.ratPt) y) (r.generalGrade h D p y))
    (hB : ∀ j, B j = C.A.column j y) (u : Fin d) :
    let t := (I₀ x).t y
    let s := (I₀ x').t y
    (∑ v, fibreEval y (B.repr (K.A.column u y) v) • (C.quotient hle hf).v v t) -
      ((I₀ x).m.generalFrame t).symm
        ((I₀ x').m.generalFrame s ((K.quotient hle' hf').v u s)) ∈
      (I₀ x).m.gauged (p+1) t := by
  intro t s
  have ht : t ∈ sncBox (normalAxes (I₀ x).n (I₀ x).C.dim) δ :=
    (I₀ x).zone_off (Set.Subset.refl _) ⟨⟨y,hy⟩,hi⟩
  have he := (hf t ht).2.1
  have h₁ : (I₀ x).point t = y := (I₀ x).point_coord hi.1
  have h₂ : (I₀ x').point s = y := (I₀ x').point_coord hk.1
  rw [h₁] at he
  have ex (v) : (C.quotient hle hf).v v t = C.vec v y := congrArg (C.vec v) h₁
  have ey : (K.quotient hle' hf').v u s = K.vec u y := congrArg (K.vec u) h₂
  simp only [ex,ey,← he]
  exact C.vec_change K hi.1 hk.1 hy B hB u
end ChartLift

#print axioms GeneralChart.plot_agrees
#print axioms ChartLift.vec_change
#print axioms ChartLift.quotient_change
end SelectedFrame.Restriction
end Positive.Active
end
