import GenusAnyFrame40
import GenusFiltration40

/-! # Filtered lifts of words in arbitrary gauged quotient columns

Choose the columns and the radius separately in each grade. In a flat chart we lift
using the unprojected columns, applying the graded projections only to compare with
storage. In particular, holomorphicity of the moving splitting is not required.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
open Higgs.Plucker Deng.GradeDet
set_option autoImplicit false
set_option maxRecDepth 4096

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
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
open Higgs.Plucker.BaseGauge
variable (x : D.Z.ratPt)
local notation "Aₓ" => normalAxes (GeneralChart.n (I₀ x)) (CrossingChart.dim (GeneralChart.C (I₀ x)))
local notation "zₓ" => fun y ↦ logBranch (Aₓ) (GeneralChart.t (I₀ x) y)
open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "E₁" => chartSpace G b F.A F.q F.i₀
local notation "Δₐ" => D.boundary.divisor
local notation "eF" => r.boxToFlat h D x
local notation "ℓₓ" => r.boundaryRank h D x
local notation "Sₓ" => r.boundarySteps h D x

/-- A chosen quotient representative, gauged and projected in the box marking. -/
def mixedColumn {δ : ↥(Sₓ) → ℝ}
    (X : ∀ p : ↥(Sₓ), (I₀ x).m.QuotColumns (δ p) p.val (ℓₓ p.val))
    (p : ↥(Sₓ)) (i : Fin (ℓₓ p.val)) (y : D.Z.ratPt) : Cn k₀ :=
  (r.boundaryFlag h D x y).Q p.val
    ((I₀ x).m.gaugeAt ((zₓ) y) ((X p).v i ((I₀ x).t y)))

/-- The word in the projected columns of `X`, before the change to storage marking. -/
def mixedTensorColumn {δ : ↥(Sₓ) → ℝ}
    (X : ∀ p : ↥(Sₓ), (I₀ x).m.QuotColumns (δ p) p.val (ℓₓ p.val))
    {ι : Type} [Fintype ι]
    (w : ι → r.boundaryLetter h D x (Sₓ)) (y : D.Z.ratPt) :
    PiTensorProduct ℂ (fun _ : ι ↦ Cn k₀) :=
  PiTensorProduct.tprod ℂ (fun i ↦ r.mixedColumn h D x X (w i).1 (w i).2 y)

private def mixedFlatColumn {δ : ↥(Sₓ) → ℝ}
    (X : ∀ p : ↥(Sₓ), (I₀ x).m.QuotColumns (δ p) p.val (ℓₓ p.val))
    (K : 𝓘) (p : ↥(Sₓ))
    (i : Fin (ℓₓ p.val)) (y : D.Z.ratPt) : E₁ :=
  eF K y ((I₀ x).m.gaugeAt ((zₓ) y) ((X p).v i ((I₀ x).t y)))

local notation "fₓ" => r.mixedFlatColumn h D x

/-- One neighbourhood per grade works for all columns and all flat charts. -/
private theorem mixedFlatColumn_near {δ : ↥(Sₓ) → ℝ}
    (X : ∀ p : ↥(Sₓ), (I₀ x).m.QuotColumns (δ p) p.val (ℓₓ p.val))
    (p : ↥(Sₓ)) (hpos : 0 < δ p) :
    ∀ᶠ y in 𝓝 x, y.val.support ∉ Δ → ∀ K : 𝓘, y ∈ K.W → ∀ i : Fin (ℓₓ p.val),
      (∀ l : Dual ℂ E₁, HolAt (fun z ↦ l (fₓ X K p i z)) y) ∧
      fₓ X K p i y ∈ (K.patch.flag y).fil p.val ∧
      (K.patch.flag y).Q p.val (fₓ X K p i y) = eF K y (r.mixedColumn h D x X p i y) := by
  let I := I₀ x
  filter_upwards [I.zone_mem hpos] with y hp hy K hk i
  have ht : I.t y ∈ sncBox (normalAxes I.n I.C.dim) (δ p) :=
    I.zone_off (Set.Subset.refl _) ⟨⟨y, hy⟩, hp⟩
  have hv : HolAt (fun z ↦ (X p).v i (I.t z)) y :=
    (holAt_of_analyticAt ((X p).hol _ ht i)).comp ((crossing_coord D I.ι I.C).2.1 hp.1)
  have hf := (I.m.mem_gauged p.val _).mp ((X p).mem _ ht i)
  obtain ⟨he, hi⟩ := r.boxToFlat_preserves h D x K hy hp.1 hk
  exact ⟨r.boundaryGauge_hol h D x K hy hp.1 hk hv,
    (he p.val _).mpr hf, he.graded_projection hi p.val _⟩

local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h

/-- The chosen words stored on the active complement, with the original word indices. -/
def mixedReading {δ : ↥(Sₓ) → ℝ}
    (X : ∀ p : ↥(Sₓ), (I₀ x).m.QuotColumns (δ p) p.val (ℓₓ p.val))
    (W : Set D.Z.ratPt) (n : ℕ) (d : ℤ)
    (j : r.boundaryWords h D x (Factors n (w₊) (u₊)) d)
    (q : OffOn Δₐ W) : Flat (sizeAt n (w₊) (u₊)) E₁ :=
  r.boundaryStore h D x W n q (r.mixedTensorColumn h D x X j.val q.val.val)

open private hol_tprod_probe from DengTensorGradeLift
open private word_projection from GenusFiltration40

/-- Near `x` on the full complement, all the stored words admit filtered lifts as germs
on the active complement. No growth estimate or restriction on the spectrum is used. -/
theorem mixedReading_liftAt {δ : ↥(Sₓ) → ℝ}
    (X : ∀ p : ↥(Sₓ), (I₀ x).m.QuotColumns (δ p) p.val (ℓₓ p.val))
    (W : Set D.Z.ratPt) (n : ℕ) (d : ℤ)
    (hδ : ∀ p, 0 < δ p ∧ δ p ≤ (I₀ x).C.radius) :
    ∀ᶠ q in punctOn Δ x W, ∀ j : r.boundaryWords h D x (Factors n (w₊) (u₊)) d,
      (r.degreeReadings h D n d W).LiftAt (r.mixedReading h D x X W n d j) (onActive D W q) := by
  have ha := eventually_all.mpr fun p : ↥(Sₓ) ↦ r.mixedFlatColumn_near h D x X p (hδ p).1
  have hb := ((I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch).and ha
  have ho : IsOpen {z : D.Z.ratPt | z.val.support ∉ Δ} :=
    (𝒜).snc.isClosed.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually hb.eventually_nhds] with q hq j K hk
  change q.val.val ∈ K.domain at hk
  let w := fun i : Factors n (w₊) (u₊) ↦ (j.val i).1.val
  let v := fun (z : OffOn Δₐ W) (i : Factors n (w₊) (u₊)) ↦
    fₓ X K (j.val i).1 (j.val i).2 z.val.val
  refine ⟨fun z ↦ PiTensorProduct.tprod ℂ (v z), fun l ↦ hol_tprod_probe v ?_ l, ?_⟩
  · intro i a
    have hh := hq.self_of_nhds.2 (j.val i).1 q.val.property K hk.1 (j.val i).2
    exact (hh.1 a).comp (f := fun z : OffOn Δₐ W ↦ z.val.val) (x := onActive D W q)
      (hol_val_val (onActive D W q))
  have ht := (hol_val_val (onActive D W q)).continuousAt
  filter_upwards [ht.eventually hq, ht.eventually (ho.eventually_mem q.val.property)] with z hz hy hK
  change z.val.val ∈ K.domain at hK
  have hv (i : Factors n (w₊) (u₊)) := (hz.2 (j.val i).1 hy K hK.1 (j.val i).2).2
  have hw := word_projection (K.patch.flag z.val.val) w (v z) j.property (fun i ↦ (hv i).1)
  refine ⟨hw.1, hw.2.trans ?_⟩
  refine Eq.trans ?_ (r.boundaryStore_read h D x W n K (q := z) hy hz.1 hK
    (r.mixedTensorColumn h D x X j.val z.val.val)).symm
  rw [mixedTensorColumn, PiTensorProduct.map_tprod]
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i ↦ (hv i).2)

end SelectedFrame.Restriction
end Positive.Active
end
