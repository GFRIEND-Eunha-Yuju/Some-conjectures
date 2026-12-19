import DengBoundaryMetricFrame

/-! # Filtered representatives for the boundary words

On the original punctured sheet, use the regular quotient lifts *before*
projection. The general frame, read in a flat chart, cancels changes of
logarithm. No holomorphicity of the moving orthogonal splitting is used.
-/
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
open Higgs.Plucker Deng.GradeDet
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Deng.BoundaryMetric

/-- A word in the filtration represents the word of its graded classes.
The difference lies one step higher, including for the empty word. -/
private theorem word_projection {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] {M : Model V} (Q : Flag M) {d : ℤ}
    (w : ι → ℤ) (v : ι → V) (hd : ∑ i, w i = d) (hv : ∀ i, v i ∈ Q.fil (w i)) :
    let T := tensorHodgeGrading ι (HodgeAdapter.grading Q)
    PiTensorProduct.tprod ℂ v ∈ T.step d ∧
      T.proj d (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ (fun i ↦ Q.Q (w i) (v i)) := by
  subst d
  intro T
  let u := fun i ↦ Q.Q (w i) (v i)
  have hm (i) : u i ∈ Q.grade (w i) := Q.Q_mem _ _
  have hu : PiTensorProduct.tprod ℂ u ∈ T.piece (∑ i, w i) :=
    tprod_mem_tensorWeightSpace (p := id) (w := w) rfl hm
  have hs : PiTensorProduct.tprod ℂ v - PiTensorProduct.tprod ℂ u ∈ T.step ((∑ i, w i) + 1) := by
    refine tensorLift_sub (HodgeAdapter.grading Q) w ?_ ?_ ?_
    · intro i; rw [grading_step]; exact hv i
    · intro i; rw [grading_step]; exact (hm i).1
    · intro i
      rw [grading_step]
      exact (projected_eq_iff Q (hv i) (hm i).1).mp
        ((Q_on_grade Q (w i) (hm i)).trans (ite_eq_left rfl)).symm
  refine ⟨?_, tensorProj_eq T hu hs⟩
  rw [← sub_add_cancel (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ u)]
  exact Submodule.add_mem _ (T.step_antitone (by omega) hs) (T.piece_le_step le_rfl hu)

end Deng.BoundaryMetric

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
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
local notation "aₓ" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "E₁" => chartSpace G b F.A F.q F.i₀
local notation "Δₐ" => D.boundary.divisor
local notation "eF" => r.boxToFlat h D x
local notation "ℓₓ" => r.boundaryRank h D x
local notation "Sₓ" => r.boundarySteps h D x

/-- A regular column in gauge coordinates has holomorphic scalar probes in
any flat marking. The two markings need not use the same reference basis. -/
theorem boundaryGauge_hol (K : 𝓘) {y : D.Z.ratPt} (hy : y.val.support ∉ Δ)
    (hp : y ∈ (I₀ x).C.patch) (hk : y ∈ K.W) {v : D.Z.ratPt → Cn k₀} (hv : HolAt v y)
    (l : Dual ℂ E₁) :
    HolAt (fun z ↦ l (eF K z ((I₀ x).m.gaugeAt ((zₓ) z) (v z)))) y := by
  let I := I₀ x
  let c := crossingOpen D I.ι I.C
  let B := I.box ∩ I.point ⁻¹' K.W
  obtain ⟨ht, _⟩ := I.at_off hp hy
  have he : I.point (I.t y) = y := I.point_coord hp
  have hpt := (I.point_box ht).2.2.2
  have hB : B ∈ 𝓝 (I.t y) := inter_mem ((sncBox_open _).mem_nhds ht)
    (hpt.continuousAt.preimage_mem_nhds (K.opened.mem_nhds (he.symm ▸ hk)))
  have hm : Set.MapsTo c B (D.w.pt ⁻¹' K.W) := by
    intro t ht'
    have hct : D.w.pt (c t) = I.point t := (crossing_coord D I.ι I.C).2.2.2.2.2 t ht'.1
    change D.w.pt (c t) ∈ K.W
    rw [hct]; exact ht'.2
  have hc : ContinuousOn c B := (crossingOpen_hol D I.ι I.C).continuousOn.mono Set.inter_subset_left
  have ha := (I.m.generalFrame_analytic ht hB (K.patch.cont.comp hc hm)
    (fun t ht' ↦ K.patch.covers (hm ht')) ((show HolAt v (I.point (I.t y)) from he.symm ▸ hv).comp
      hpt).analyticAt).1
  let L := l.comp ((aₓ).trans K.coord.symm).toLinearMap
  have hl := holAt_of_analyticAt ((L.toContinuousLinearMap.analyticAt _).comp ha)
  apply (hl.comp ((crossing_coord D I.ι I.C).2.1 hp)).congr
  filter_upwards [I.C.open_patch.eventually_mem hp] with z hz
  change L ((r.markingToFibre (aₓ) (K.patch.frame (c (I.t z)))).symm
    (I.m.generalFrame (I.t z) (v (I.point (I.t z))))) = _
  rw [I.point_coord hz]
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, markingToFibre,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The actual (unprojected) column transported to the indicated flat chart. -/
def boundaryFlatColumn (K : 𝓘) (p : ℤ) (i : Fin (ℓₓ p)) (y : D.Z.ratPt) : E₁ :=
  eF K y ((I₀ x).m.gaugeAt ((zₓ) y) ((r.boundaryLift h D x p).vec i y))

local notation "fₓ" => r.boundaryFlatColumn h D x

/-- One neighbourhood works for every flat chart meeting the punctured box. -/
theorem boundaryFlatColumn_near (p : ℤ) :
    ∀ᶠ y in 𝓝 x, y.val.support ∉ Δ → ∀ K : 𝓘, y ∈ K.W → ∀ i : Fin (ℓₓ p),
      (∀ l : Dual ℂ E₁, HolAt (fun z ↦ l (fₓ K p i z)) y) ∧
      fₓ K p i y ∈ (K.patch.flag y).fil p ∧
      (K.patch.flag y).Q p (fₓ K p i y) = eF K y (r.boundaryColumn h D x p i y) := by
  let I := I₀ x
  let C := r.boundaryLift h D x p
  filter_upwards [I.C.open_patch.eventually_mem I.C.mem_patch, C.A.op.eventually_mem C.mem,
    r.general_stepImage_near h D p x (I.rankBound_arbitrary p)] with y hp hc hs hy K hk i
  have hg : C.vec i y ∈ I.m.gauged p (I.t y) := by
    rw [← hs hy]
    exact Submodule.subset_span ⟨C.A.v i y, rfl⟩
  have hf := (I.m.mem_gauged p _).mp hg
  obtain ⟨he, hi⟩ := r.boxToFlat_preserves h D x K hy hp hk
  exact ⟨r.boundaryGauge_hol h D x K hy hp hk (C.vec_hol i hc hp),
    (he p _).mpr hf, he.graded_projection hi p _⟩

variable (W : Set D.Z.ratPt) (n : ℕ) (d : ℤ)
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "J₊" => r.boundaryWords h D x (T₊) d
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "bₓ" => r.boundaryReading h D x W n d
local notation "incₐ" => onActive D W
open private hol_tprod_probe from DengTensorGradeLift

/-- All actual boundary words admit filtered lifts in every flat chart.
The germ is taken in the active complement, at points of the original
punctured sheet. Unipotence is needed for the estimates, not for this lift. -/
theorem boundaryReading_liftAt :
    ∀ᶠ q in punctOn Δ x W, ∀ j : J₊, (Cᵈ).LiftAt (bₓ j) (incₐ q) := by
  have ha := eventually_all.mpr fun p : ↥(Sₓ) ↦ r.boundaryFlatColumn_near h D x p.val
  have hb := ((I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch).and ha
  have ho : IsOpen {z : D.Z.ratPt | z.val.support ∉ Δ} :=
    (𝒜).snc.isClosed.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually hb.eventually_nhds] with q hq j K hk
  change q.val.val ∈ K.domain at hk
  let w := fun i : T₊ ↦ (j.val i).1.val
  let v := fun (z : OffOn Δₐ W) (i : T₊) ↦ fₓ K (w i) (j.val i).2 z.val.val
  refine ⟨fun z ↦ PiTensorProduct.tprod ℂ (v z), fun l ↦ hol_tprod_probe v ?_ l, ?_⟩
  · intro i a
    have hh := hq.self_of_nhds.2 (j.val i).1 q.val.property K hk.1 (j.val i).2
    exact (hh.1 a).comp (f := fun z : OffOn Δₐ W ↦ z.val.val) (x := incₐ q)
      (hol_val_val (incₐ q))
  have ht := (hol_val_val (incₐ q)).continuousAt
  filter_upwards [ht.eventually hq, ht.eventually (ho.eventually_mem q.val.property)] with z hz hy hK
  change z.val.val ∈ K.domain at hK
  have hv (i : T₊) := (hz.2 (j.val i).1 hy K hK.1 (j.val i).2).2
  have hw := BoundaryMetric.word_projection (K.patch.flag z.val.val) w (v z) j.property
    (fun i ↦ (hv i).1)
  refine ⟨hw.1, hw.2.trans ?_⟩
  refine Eq.trans ?_ (r.boundaryStore_read h D x W n K (q := z) hy hz.1 hK
    (r.boundaryTensorColumn h D x j.val z.val.val)).symm
  rw [boundaryTensorColumn, PiTensorProduct.map_tprod]
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i ↦ (hv i).2)

/-- In any graph chart the coefficients of the actual projected boundary
words are holomorphic, without treating the projection as a holomorphic map. -/
theorem boundaryReading_hol_encodeChart (K : 𝓘) {B : Flag K.model} {κ : Type} [Fintype κ]
    (g : Basis κ ℂ (K.degreePiece n d B)) :
    ∀ᶠ q in punctOn Δ x W, q.val.val ∈ K.domain → K.patch.flag q.val.val ∈ B.hood →
      ∀ (j : J₊) (i : κ), HolAt (fun z ↦ K.degreeEncodeChart n d g z (bₓ j z) i) (incₐ q) := by
  filter_upwards [r.boundaryReading_liftAt h D x W n d] with q hq hk hb j i
  exact K.degree_hol_encodeChart n d g (p := incₐ q) hk hb (hq j) i

/-- With the selected unipotent returns the same liftable columns form a
basis of the entire value space of the actual degree readings. -/
theorem boundaryReading_liftAt_basis (hm : r.BoundaryMeridians h D x) :
    ∀ᶠ q in punctOn Δ x W, ∃ B : Basis (J₊) ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = bₓ j (incₐ q) ∧ (Cᵈ).LiftAt (bₓ j) (incₐ q) := by
  filter_upwards [r.boundaryReading_basis h D x W n d hm,
    r.boundaryReading_liftAt h D x W n d] with q hb hl
  obtain ⟨B, he⟩ := hb
  exact ⟨B, fun j ↦ ⟨he j, hl j⟩⟩

#print axioms boundaryGauge_hol
#print axioms boundaryFlatColumn_near
#print axioms boundaryReading_liftAt
#print axioms boundaryReading_hol_encodeChart
#print axioms boundaryReading_liftAt_basis
end SelectedFrame.Restriction
end Positive.Active
end
