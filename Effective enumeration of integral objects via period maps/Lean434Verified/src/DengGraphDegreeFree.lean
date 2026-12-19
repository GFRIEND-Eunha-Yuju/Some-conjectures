import DengGraphReadFree
import DengGraphWeightDegree

/-! # Analytic charts and local freeness in every tensor degree

Only the filtered step and the projection depend on `k`. We use the same flat
changes of marking, fixed graph coordinates and polarized length as for the
initial degree. In particular, neither a holomorphic Hodge splitting nor a
bound on the lengths of coordinate sections is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6500
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "𝓘" => r.ResolvedPluckerChart h D
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ) (k : ℤ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Δ" => D.boundary.divisor
local notation "C₊" => r.positiveCocycle h D
local notation "E₊" => Flat (σ₊) E₀

variable {U : Set D.Z.ratPt}
local notation "Cᵈ" => r.degreeReadings h D n k U

namespace ResolvedPluckerChart
open Deng.GraphReadChart
open private tensorChange_read hol_chartFlag from DengGraphReadChart
variable {r h D} (I K : r.ResolvedPluckerChart h D) {p : OffOn D.boundary.divisor U}

private theorem degree_transport_read (hi : p.val.val ∈ I.domain) (hk : p.val.val ∈ K.domain)
    {v z : E₊} (hv : v ∈ (Cᵈ).step I p) (hz : (Cᵈ).proj I p v = (Cᵈ).read I p hi z) :
    let w := PiTensorProduct.map (fun _ : T₊ ↦ (I.change K hi.1 hk.1).toLinearMap) v
    w ∈ (Cᵈ).step K p ∧ (Cᵈ).proj K p w = (Cᵈ).read K p hk z := by
  obtain ⟨he, hi'⟩ := I.preserves K hi.1 hk.1
  have ht := GraphReadChart.transport (ι := T₊) (k := k) he hi' (v := v) hv
  exact ⟨ht.1, ht.2.trans ((congrArg (PiTensorProduct.map (fun _ : T₊ ↦
    (I.change K hi.1 hk.1).toLinearMap)) hz).trans (tensorChange_read n I K hi hk z))⟩

/-- In the chosen marking the space of admissible values is precisely the
specified tensor grade. -/
theorem degree_mem_valueSpace_iff (hi : p.val.val ∈ I.domain) (z : E₊) :
    z ∈ (Cᵈ).valueSpace p ↔ I.readingEquiv n p z ∈
      (total (T₊) (I.patch.flag p.val.val)).piece k := by
  rw [I.degree_mem_iff n hi, ← I.readingEquiv_eq n hi]
  rfl

/-- A filtered lift in a single chart gives the genuine all-chart `LiftAt`.
The change used for the holomorphic germ is frozen at the evaluation point. -/
theorem degree_liftAt_iff_one (hi : p.val.val ∈ I.domain) (s : OffOn Δ U → E₊) :
    (Cᵈ).LiftAt s p ↔ ∃ v : OffOn Δ U → E₊,
      (∀ l : Dual ℂ (E₊), HolAt (fun q ↦ l (v q)) p) ∧
      ∀ᶠ q in 𝓝 p, v q ∈ (Cᵈ).step I q ∧ (Cᵈ).proj I q (v q) = I.readingEquiv n q (s q) := by
  have hn := (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)
  constructor
  · intro hs
    obtain ⟨v, hv, ht⟩ := hs I hi
    refine ⟨v, hv, ?_⟩
    filter_upwards [hn, ht] with q hq h
    exact ⟨(h hq).1, (h hq).2.trans (LinearMap.congr_fun (I.readingEquiv_eq n hq) (s q)).symm⟩
  · rintro ⟨v, hv, ht⟩ J hj
    change p.val.val ∈ J.domain at hj
    let L := PiTensorProduct.map (fun _ : T₊ ↦ (I.change J hi.1 hj.1).toLinearMap)
    refine ⟨fun q ↦ L (v q), fun l ↦ hv (l.comp L), ?_⟩
    filter_upwards [hn, ht, (hol_val_val p).continuousAt.eventually
      (I.change_germ J hi.1 hj.1)] with q hq hqv hc hqj
    change q.val.val ∈ J.domain at hqj
    have he := hqv.2.trans (LinearMap.congr_fun (I.readingEquiv_eq n hq) (s q))
    have h := I.degree_transport_read n k J hq hqj hqv.1 he
    rw [hc hq.1 hqj.1] at h
    exact h

/-- The fixed graded fibre for a graph chart with centre `B`. -/
abbrev degreePiece (B : Flag I.model) : Submodule ℂ (E₊) :=
  (total (T₊) B).piece k

variable {B : Flag I.model} {κ : Type} [Fintype κ] (g : Basis κ ℂ (I.degreePiece n k B))

/-- Read a stored section in fixed central coordinates. -/
def degreeEncodeChart (p : OffOn Δ U) : (E₊) →ₗ[ℂ] (κ → ℂ) :=
  (GraphReadChart.encode g (I.patch.flag p.val.val)).comp (I.readingEquiv n p).toLinearMap

/-- Return central coefficients to storage, after projection in the chosen marking. -/
def degreeDecodeChart (p : OffOn Δ U) : (κ → ℂ) →ₗ[ℂ] (E₊) :=
  (I.readingEquiv n p).symm.toLinearMap.comp (GraphReadChart.decode g (I.patch.flag p.val.val))

theorem read_degreeDecodeChart (p : OffOn Δ U) (t : κ → ℂ) :
    I.readingEquiv n p (I.degreeDecodeChart n k g p t) =
      GraphReadChart.decode g (I.patch.flag p.val.val) t :=
  (I.readingEquiv n p).apply_symm_apply _

theorem degreeDecodeChart_mem (hi : p.val.val ∈ I.domain) (t : κ → ℂ) :
    I.degreeDecodeChart n k g p t ∈ (Cᵈ).valueSpace p := by
  rw [I.degree_mem_valueSpace_iff n k hi, I.read_degreeDecodeChart]
  exact (total (T₊) (I.patch.flag p.val.val)).proj_mem _ _

theorem degreeEncodeChart_decodeChart (hb : I.patch.flag p.val.val ∈ B.hood) (t : κ → ℂ) :
    I.degreeEncodeChart n k g p (I.degreeDecodeChart n k g p t) = t := by
  change GraphReadChart.encode g _ (I.readingEquiv n p (I.degreeDecodeChart n k g p t)) = t
  rw [I.read_degreeDecodeChart, GraphReadChart.encode_decode g hb]

theorem degreeDecodeChart_encodeChart (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    {z : E₊} (hz : z ∈ (Cᵈ).valueSpace p) : I.degreeDecodeChart n k g p (I.degreeEncodeChart n k g p z) = z := by
  apply (I.readingEquiv n p).injective
  rw [I.read_degreeDecodeChart]
  exact GraphReadChart.decode_encode g hb ((I.degree_mem_valueSpace_iff n k hi z).mp hz)

/-- The decoder is an isomorphism onto exactly the admissible values, not the
entire storage space. -/
def degreeChartEquiv (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood) :
    (κ → ℂ) ≃ₗ[ℂ] (Cᵈ).valueSpace p where
  toFun t := ⟨I.degreeDecodeChart n k g p t, I.degreeDecodeChart_mem n k g hi t⟩
  invFun z := I.degreeEncodeChart n k g p z
  left_inv := I.degreeEncodeChart_decodeChart n k g hb
  right_inv z := Subtype.ext (I.degreeDecodeChart_encodeChart n k g hi hb z.property)
  map_add' v w := Subtype.ext (map_add (I.degreeDecodeChart n k g p) v w)
  map_smul' a v := Subtype.ext (map_smul (I.degreeDecodeChart n k g p) a v)

/-- Every coordinate of an actual lift is holomorphic in the fixed frame. -/
theorem degree_hol_encodeChart (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    {s : OffOn Δ U → E₊} (hs : (Cᵈ).LiftAt s p) (i : κ) :
    HolAt (fun q ↦ I.degreeEncodeChart n k g q (s q) i) p := by
  obtain ⟨v, hv, he⟩ := (I.degree_liftAt_iff_one n k hi s).mp hs
  refine (GraphReadChart.hol_encode g (hol_chartFlag I hi) hb hv
    (he.mono fun _ h ↦ h.1) i).congr ?_
  filter_upwards [he] with q hq
  exact congrArg (fun z ↦ GraphReadChart.encode g (I.patch.flag q.val.val) z i) hq.2

/-- For coordinate-valued sections there is no further condition. In the
reverse direction a genuine filtered representative is produced. -/
theorem degree_liftAt_decodeChart_iff (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (t : OffOn Δ U → κ → ℂ) :
    (Cᵈ).LiftAt (fun q ↦ I.degreeDecodeChart n k g q (t q)) p ↔ ∀ i, HolAt (fun q ↦ t q i) p := by
  constructor
  · intro hs i
    refine (I.degree_hol_encodeChart n k g hi hb hs i).congr ?_
    filter_upwards [(hol_chartFlag I hi).continuousAt.eventually
      (B.open_hood.eventually_mem hb)] with q hq
    exact congrFun (I.degreeEncodeChart_decodeChart n k g hq (t q)) i
  · intro ht
    apply (I.degree_liftAt_iff_one n k hi _).mpr
    refine ⟨fun q ↦ GraphReadChart.representative g (I.patch.flag q.val.val) (t q),
      hol_representative g (hol_chartFlag I hi) hb ht, ?_⟩
    exact Eventually.of_forall fun q ↦
      ⟨GraphReadChart.representative_mem g (I.patch.flag q.val.val) (t q),
        (I.read_degreeDecodeChart n k g q (t q)).symm⟩

/-- For arbitrary storage functions the pointwise graded constraint must
hold on a germ: the central projection discards the remaining components. -/
theorem degree_liftAt_iff_coordinates (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (s : OffOn Δ U → E₊) :
    (Cᵈ).LiftAt s p ↔ (∀ᶠ q in 𝓝 p, s q ∈ (Cᵈ).valueSpace q) ∧
      ∀ i, HolAt (fun q ↦ I.degreeEncodeChart n k g q (s q) i) p := by
  have hn := (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)
  constructor
  · intro hs
    refine ⟨?_, I.degree_hol_encodeChart n k g hi hb hs⟩
    obtain ⟨v, _, he⟩ := (I.degree_liftAt_iff_one n k hi s).mp hs
    filter_upwards [hn, he] with q hq hqv
    rw [I.degree_mem_valueSpace_iff n k hq, ← hqv.2]
    exact (total (T₊) (I.patch.flag q.val.val)).proj_mem _ _
  · rintro ⟨hm, ht⟩
    have hs := (I.degree_liftAt_decodeChart_iff n k g hi hb (fun q ↦ I.degreeEncodeChart n k g q (s q))).mpr ht
    apply hs.congr
    filter_upwards [hn, hm, (hol_chartFlag I hi).continuousAt.eventually
      (B.open_hood.eventually_mem hb)] with q hq hqm hqb
    exact I.degreeDecodeChart_encodeChart n k g hq hqb hqm

section Overlap
variable {B' : Flag K.model} {κ' : Type} [Fintype κ'] (g' : Basis κ' ℂ (K.degreePiece n k B'))

/-- Change from the `I` coordinates to the `K` coordinates through the
actual common fibre. Swapping the charts gives the inverse. -/
def degreeChartTransition (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood) :
    (κ → ℂ) ≃ₗ[ℂ] (κ' → ℂ) :=
  (I.degreeChartEquiv n k g hi hb).trans (K.degreeChartEquiv n k g' hk hb').symm

theorem degreeChartTransition_apply (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood) (t : κ → ℂ) :
    I.degreeChartTransition n k K g g' hi hb hk hb' t =
      K.degreeEncodeChart n k g' p (I.degreeDecodeChart n k g p t) := rfl

/-- Coordinate changes carry arbitrary holomorphic coefficient germs to
holomorphic coefficient germs. No regularity of a moving splitting is used. -/
theorem degree_hol_chartTransition (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood)
    {t : OffOn Δ U → κ → ℂ} (ht : ∀ i, HolAt (fun q ↦ t q i) p) (j' : κ') :
    HolAt (fun q ↦ K.degreeEncodeChart n k g' q (I.degreeDecodeChart n k g q (t q)) j') p :=
  K.degree_hol_encodeChart n k g' hk hb' ((I.degree_liftAt_decodeChart_iff n k g hi hb t).mpr ht) j'

/-- Every entry of the transition matrix is holomorphic on the overlap. -/
theorem degree_hol_chartTransition_entry [DecidableEq κ]
    (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood) (i : κ) (j' : κ') :
    HolAt (fun q ↦ K.degreeEncodeChart n k g' q (I.degreeDecodeChart n k g q (Pi.single i 1)) j') p :=
  I.degree_hol_chartTransition n k K g g' hi hb hk hb' (t := fun _ ↦ Pi.single i 1)
    (fun _ ↦ regAt_const) j'

end Overlap

/-- One pair of maps works at every nearby point, for every germ. The basis
can be any finite basis of the chosen central tensor grade. -/
theorem degree_chart_at (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood) :
    let A := I.degreeEncodeChart n k (U := U) g
    let L := I.degreeDecodeChart n k (U := U) g
    ∀ᶠ q in 𝓝 p,
      (∀ v, A q (L q v) = v) ∧
      (∀ z ∈ (Cᵈ).valueSpace q, L q (A q z) = z) ∧
      LinearMap.range (L q) = (Cᵈ).valueSpace q ∧
      (∀ s : OffOn Δ U → E₊, (Cᵈ).LiftAt s q ↔
        (∀ᶠ u in 𝓝 q, s u ∈ (Cᵈ).valueSpace u) ∧ ∀ i, HolAt (fun u ↦ A u (s u) i) q) ∧
      (∀ t : OffOn Δ U → κ → ℂ,
        (Cᵈ).LiftAt (fun u ↦ L u (t u)) q ↔ ∀ i, HolAt (fun u ↦ t u i) q) := by
  dsimp only
  filter_upwards [(hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi),
    (hol_chartFlag I hi).continuousAt.eventually (B.open_hood.eventually_mem hb)]
    with q hq hbq
  refine ⟨I.degreeEncodeChart_decodeChart n k g hbq, fun z hz ↦ I.degreeDecodeChart_encodeChart n k g hq hbq hz,
    ?_, I.degree_liftAt_iff_coordinates n k g hq hbq, I.degree_liftAt_decodeChart_iff n k g hq hbq⟩
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact I.degreeDecodeChart_mem n k g hq v
  · exact fun z hz ↦ ⟨_, I.degreeDecodeChart_encodeChart n k g hq hbq hz⟩

end ResolvedPluckerChart

/-- At every off-boundary point one fixed finite set of coordinates works
throughout a neighbourhood, for all sections and all choices of `U`. -/
theorem degreeReadings_chart (p : OffOn Δ U) :
    ∃ (d : ℕ) (A : OffOn Δ U → (E₊) →ₗ[ℂ] (Fin d → ℂ))
      (L : OffOn Δ U → (Fin d → ℂ) →ₗ[ℂ] (E₊)),
      ∀ᶠ q in 𝓝 p,
        (∀ v, A q (L q v) = v) ∧
        (∀ z ∈ (Cᵈ).valueSpace q, L q (A q z) = z) ∧
        LinearMap.range (L q) = (Cᵈ).valueSpace q ∧
        (∀ s : OffOn Δ U → E₊, (Cᵈ).LiftAt s q ↔
          (∀ᶠ u in 𝓝 q, s u ∈ (Cᵈ).valueSpace u) ∧ ∀ i, HolAt (fun u ↦ A u (s u) i) q) ∧
        (∀ t : OffOn Δ U → Fin d → ℂ,
          (Cᵈ).LiftAt (fun u ↦ L u (t u)) q ↔ ∀ i, HolAt (fun u ↦ t u i) q) := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  let B : Flag I.model := I.patch.flag p.val.val
  let g := GraphReadChart.centralBasis (T₊) B k
  exact ⟨finrank ℂ (I.degreePiece n k B), I.degreeEncodeChart n k (B := B) g,
    I.degreeDecodeChart n k (B := B) g, I.degree_chart_at n k g hi B.mem_hood⟩

open Deng.GraphReadFree

/-- Every filtered lift has continuous projected Hodge length at its centre,
without any growth assumption on the section. -/
theorem degreeReadings_continuousAt_norm (p : OffOn Δ U) {s : OffOn Δ U → E₊}
    (hs : (Cᵈ).LiftAt s p) : ContinuousAt (fun q ↦ ‖(Cᵈ).metric q (s q)‖) p := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  obtain ⟨v, hv, he⟩ := hs I hi
  have hc : ContinuousAt (fun q : OffOn Δ U ↦ I.patch.flag q.val.val) p :=
    (I.patch.hol hi.1).continuousAt.comp (f := fun q : OffOn Δ U ↦ q.val.val) (hol_val_val p).continuousAt
  refine (continuousAt_proj_norm hc k (u := v) (fun l ↦ (hv l).continuousAt)).congr ?_
  filter_upwards [he, (hol_val_val p).continuousAt.eventually
    (I.open_domain.eventually_mem hi)] with q hq hqi
  change tensorHodgeNorm (I.patch.flag q.val.val) ((Cᵈ).proj I q (v q)) = _
  rw [(hq hqi).2]
  exact r.gradeReadings_metric_read h D n q I hqi (s q)

theorem degreeReadings_metric_bounded (p : OffOn Δ U) {s : OffOn Δ U → E₊}
    (hs : (Cᵈ).LiftAt s p) : ∃ B : ℝ, ∀ᶠ q in 𝓝 p, ‖(Cᵈ).metric q (s q)‖ ≤ B := by
  have hc := r.degreeReadings_continuousAt_norm h D n k p hs
  refine ⟨‖(Cᵈ).metric p (s p)‖ + 1, ?_⟩
  exact (hc.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ hq ↦ hq.le

/-- Off the boundary the metric estimate imposes no extra condition on a
locally liftable section. -/
theorem degreeReadings_weight_iff_lift_off (p : OffOn Δ U) (s : OffOn Δ U → E₊) :
    (Cᵈ).Weight s p.val.val ↔ ∀ᶠ q in 𝓝 p, (Cᵈ).LiftAt s q := by
  constructor
  · intro hs
    rw [← FilteredReadings.punctOn_eq_nhds_off]
    exact hs.1
  · intro hs
    exact FilteredReadings.weight_of_bounded_off D.active_snc.isClosed hs
      (r.degreeReadings_metric_bounded h D n k p hs.self_of_nhds)

/-- The finite rank can be taken to be the dimension of the actual space of
admissible values, including when that space vanishes. -/
theorem degreeReadings_freeAt_finrank (p : OffOn Δ U) (hU : U ∈ 𝓝 p.val.val) :
    (Cᵈ).toMod.FreeAt p.val.val (Fin (finrank ℂ ((Cᵈ).valueSpace p))) := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  let B : Flag I.model := I.patch.flag p.val.val
  let g := GraphReadChart.centralBasis (T₊) B k
  let d := finrank ℂ (I.degreePiece n k B)
  have e := I.degreeChartEquiv n k g hi B.mem_hood
  have hd : d = finrank ℂ ((Cᵈ).valueSpace p) := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using e.finrank_eq
  rw [← hd]
  have hchart := I.degree_chart_at n k g hi B.mem_hood
  refine (Cᵈ).freeAt_of_chart p D.active_snc.isClosed hU (I.degreeEncodeChart n k g)
    (I.degreeDecodeChart n k g) hchart ?_
  intro i
  apply r.degreeReadings_metric_bounded h D n k p
  exact (hchart.self_of_nhds.2.2.2.2 (fun _ ↦ Pi.basisFun ℂ (Fin d) i)).mpr fun _ ↦ regAt_const

/-- On the interior of the chosen open set away from the divisor, the
analytic sheaf of zero-weight graded readings is locally free of finite rank. -/
theorem degreeReadings_freeAt (p : OffOn Δ U) (hU : U ∈ 𝓝 p.val.val) :
    ∃ d : ℕ, (Cᵈ).toMod.FreeAt p.val.val (Fin d) :=
  ⟨_, r.degreeReadings_freeAt_finrank h D n k p hU⟩

/-- No neighbourhood hypothesis is needed for the sheaf on the entire model. -/
theorem degreeReadings_freeAt_off (y : D.Z.ratPt) (hy : y.val.support ∉ Δ) :
    ∃ d : ℕ, (r.degreeReadings h D n k Set.univ).toMod.FreeAt y (Fin d) :=
  r.degreeReadings_freeAt h D n k (U := Set.univ) ⟨⟨y,hy⟩, Set.mem_univ _⟩ Filter.univ_mem

end SelectedFrame.Restriction
end Positive.Active
end
