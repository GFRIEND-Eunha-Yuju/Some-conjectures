import GenusMixedModels40
import DengExtraDense

/-! # Graded words at mixed crossings for arbitrary spectrum

Keep the active-boundary sheaf throughout. The original complement is used
only to read a section in columns. Pointwise inversion of these columns does
not assert subpower growth of the inverse at the crossing.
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

/-- A finite constant at one point. It is not a uniform growth estimate. -/
private theorem point_inverse {l : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} (Q : Flag M) (f : Cn l →ₗ[ℂ] V)
    (hf : Function.Injective f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖u‖ ≤ K * hodgeNorm Q (f u) := by
  let g := (hodgeCoords Q).toLinearMap.comp f
  have hg : LinearMap.ker g = ⊥ := LinearMap.ker_eq_bot.mpr ((hodgeCoords Q).injective.comp hf)
  let L := g.leftInverse.toContinuousLinearMap
  refine ⟨‖L‖,norm_nonneg _,fun u ↦ ?_⟩
  have hh := L.le_opNorm (g u)
  have he : L (g u) = u := LinearMap.leftInverse_apply_of_inj hg _
  rw [he] at hh
  rw [← norm_hodgeCoords]
  exact hh

/-- The measuring maps may use unrelated isometries at different points.
Continuity of all measured lengths still gives a *uniform* inverse bound
in a neighbourhood of every point with injective measurement. -/
private theorem local_inverse {X E : Type} [TopologicalSpace X] {x : X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (L : X → Cn m →ₗ[ℂ] E)
    (hi : Function.Injective (L x))
    (hc : ∀ v, ContinuousAt (fun q ↦ ‖L q v‖) x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in 𝓝 x, ∀ v, ‖v‖ ≤ K * ‖L q v‖ := by
  have joint (v : Cn m) : ContinuousAt (fun z : X × Cn m ↦ ‖L z.1 z.2‖) (x,v) := by
    let b := Pi.basisFun ℂ (Fin m)
    let t := fun z : X × Cn m ↦ ∑ i, ‖z.2 i - v i‖ * ‖L z.1 (b i)‖
    have hfst : ContinuousAt (fun z : X × Cn m ↦ z.1) (x,v) := continuousAt_fst
    have ht : ContinuousAt t (x,v) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      exact (((continuous_apply i).comp continuous_snd).continuousAt.sub continuousAt_const).norm.mul
        (ContinuousAt.comp (g := fun q ↦ ‖L q (b i)‖) (f := fun z : X × Cn m ↦ z.1) (hc (b i)) hfst)
    have hz : t (x,v) = 0 := by simp [t]
    have h : ContinuousAt (fun z : X × Cn m ↦ ‖L z.1 v‖) (x,v) :=
      ContinuousAt.comp (g := fun q ↦ ‖L q v‖) (f := fun z : X × Cn m ↦ z.1) (hc v) hfst
    have hlo : Tendsto (fun z : X × Cn m ↦ ‖L z.1 v‖ - t z) (𝓝 (x,v)) (𝓝 ‖L x v‖) := by
      simpa only [hz,sub_zero] using h.tendsto.sub ht.tendsto
    have hup : Tendsto (fun z : X × Cn m ↦ ‖L z.1 v‖ + t z) (𝓝 (x,v)) (𝓝 ‖L x v‖) := by
      simpa only [hz,add_zero] using h.tendsto.add ht.tendsto
    change Tendsto (fun z : X × Cn m ↦ ‖L z.1 z.2‖) (𝓝 (x,v)) (𝓝 ‖L x v‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    all_goals
      filter_upwards with z
      have hb : |‖L z.1 z.2‖ - ‖L z.1 v‖| ≤ t z := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [← map_sub, ← b.sum_repr (z.2 - v), map_sum]
        refine (norm_sum_le _ _).trans ?_
        simp only [map_smul, norm_smul, b, Pi.basisFun_repr, Pi.sub_apply, t, le_refl]
      linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have he : ∀ᶠ t : ℝ × X in 𝓝 (0,x), ∀ v ∈ sphere (0 : Cn m) 1, t.1 < ‖L t.2 v‖ := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by rintro rfl; simp at hv
    have h1 : ContinuousAt (fun z : (ℝ × X) × Cn m ↦ z.1.1) ((0,x),v) :=
      (continuous_fst.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun z : (ℝ × X) × Cn m ↦ ‖L z.1.2 z.2‖) ((0,x),v) :=
      ContinuousAt.comp (g := fun y : X × Cn m ↦ ‖L y.1 y.2‖)
        (f := fun z : (ℝ × X) × Cn m ↦ (z.1.2,z.2)) (joint v)
        ((continuous_snd.comp continuous_fst).continuousAt.prodMk continuousAt_snd)
    exact h1.eventually_lt h2 (norm_pos_iff.mpr ((map_ne_zero_iff _ hi).mpr hn))
  rw [nhds_prod_eq] at he
  obtain ⟨ε,hε,h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (he.curry.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < ε at hε
  refine ⟨ε⁻¹,inv_pos.mpr hε,?_⟩
  filter_upwards [h] with q hq v
  by_cases hv : v = 0
  · simp [hv]
  have hv' := norm_pos_iff.mpr hv
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv'.ne']
  have hb := hq ((‖v‖⁻¹ : ℝ) • v) (by simpa [mem_sphere] using hnorm)
  change ε < ‖L q ((‖v‖⁻¹ : ℝ) • v)‖ at hb
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hb
  rw [le_inv_mul_iff₀ hε,mul_comm]
  exact ((lt_inv_mul_iff₀ hv').mp hb).le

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


open private word_span basis_of_inverse from DengBoundaryMetricFrame
set_option maxHeartbeats 4200000
local notation "Qₓ" => r.boundaryFlag h D x
local notation "eₓ" => r.boundaryColumn h D x
local notation "vₓ" => r.boundaryTensorColumn h D x
local notation "Jₓ" => r.boundaryWords h D x
variable (W : Set D.Z.ratPt)

/-- Independence of the projected quotient columns follows directly from
`read_injective`, not from the logarithmic bound for unipotent returns. -/
theorem boundaryColumn_point_inverse (p : ℤ) :
    ∀ᶠ q in punctOn Δ x W, ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Cn (ℓₓ p),
      ‖u‖ ≤ K * hodgeNorm (Qₓ q.val.val) (∑ i, u i • eₓ p i q.val.val) := by
  let I := I₀ x
  let C := r.boundaryLift h D x p
  refine (C.fits_near (I.rankBound_arbitrary (p+1)) (I.rankBound_arbitrary p)).elim fun δ hfit ↦ ?_
  let X := C.quotient hfit.2.1.le (hfit.2.2 _ le_rfl)
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually (I.zone_mem hfit.1)] with q hp
  let q' : OffOn Δ (I.zone δ) := ⟨q.val,hp⟩
  have ht := I.zone_off (Set.Subset.refl _) q'
  have hq : I.t q.val.val ∈ sncBox (normalAxes I.n I.C.dim) δ := ht
  have he (i) : X.v i (I.t q.val.val) = C.vec i q.val.val :=
    congrArg (C.vec i) (I.point_coord (y := q.val.val) hp.1)
  have hj := (X.projected hfit.1 hfit.2.1.le).read_injective (logBranch_mem hq)
  obtain ⟨K,hK,hh⟩ := BoundaryMetric.point_inverse (Qₓ q.val.val) _ hj
  refine ⟨K,hK,fun u ↦ ?_⟩
  have hu := hh u
  rw [X.read_at_branch hfit.1 hfit.2.1.le hq] at hu
  simp only [map_sum, map_smul, he] at hu
  dsimp only [boundaryColumn, boundaryFlag]
  dsimp only [I, C] at hu
  with_reducible exact hu

/-- The actual words in the actual prolonged steps give a basis in each
punctured fibre. The choice of inverse constant is made *after* the point. -/
theorem boundaryTensorColumn_basis_arbitrary (ι : Type) [Fintype ι] (d : ℤ) :
    ∀ᶠ q in punctOn Δ x W,
      ∃ b : Basis (Jₓ ι d) ℂ ((tensorHodgeGrading ι (HodgeAdapter.grading (Qₓ q.val.val))).piece d),
        ∀ j, (b j).val = vₓ j.val q.val.val := by
  let w : Jₓ ι d ↪ (ι → r.boundaryLetter h D x (Sₓ)) := ⟨Subtype.val, Subtype.val_injective⟩
  have hl := eventually_all.mpr fun p : ↥(Sₓ) ↦ r.boundaryColumn_point_inverse h D x W p.val
  have hs := eventually_all.mpr fun p : ↥(Sₓ) ↦ r.boundaryColumn_span h D x W p.val
  filter_upwards [hl,hs] with q hlq hq
  choose K hK hk using hlq
  have hg (p : ↥(Sₓ)) (i : Fin (ℓₓ p.val)) : eₓ p.val i q.val.val ∈ (Qₓ q.val.val).grade p.val := by
    unfold boundaryColumn
    exact (Qₓ q.val.val).Q_mem _ _
  have hi := BoundaryMetric.sum_grades (Qₓ q.val.val) (S := Sₓ) (l := fun p ↦ ℓₓ p.val)
    (fun p i ↦ eₓ p.val i q.val.val) hg K hK hk
  have ht := BoundaryMetric.tensor_inverse (Qₓ q.val.val) (κ := r.boundaryLetter h D x (Sₓ))
    (fun a ↦ eₓ a.1.val a.2 q.val.val) (Finset.sum_nonneg fun p _ ↦ hK p) hi w
  have hspan := word_span (Qₓ q.val.val) (S := Sₓ) (Finset.Subset.refl _)
    (l := fun p ↦ ℓₓ p.val) (fun p i ↦ eₓ p.val i q.val.val) hq ι d
  refine basis_of_inverse (Qₓ q.val.val) _ (fun j : Jₓ ι d ↦ vₓ j.val q.val.val)
    (K := (∑ p, K p) ^ Fintype.card ι) ?_ ?_ ht
  · intro j
    have hm := r.boundaryTensorColumn_mem h D x j.val q.val.val
    rw [j.property] at hm
    exact hm
  · dsimp only [boundaryTensorColumn]
    with_reducible exact hspan

variable (n : ℕ) (d : ℤ)
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "J₊" => r.boundaryWords h D x (T₊) d
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "bₓ" => r.boundaryReading h D x W n d
local notation "incₐ" => onActive D W
local notation "Lₓ" => r.boundaryStore h D x W n
local notation "E₊" => Flat (sizeAt n (w₊) (u₊)) E₁

/-- A basis that is holomorphically liftable in the *active* bundle at
points of the full complement, with no hypothesis on boundary returns. -/
theorem boundaryReading_liftAt_basis_arbitrary :
    ∀ᶠ q in punctOn Δ x W, ∃ B : Basis (J₊) ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = bₓ j (incₐ q) ∧ (Cᵈ).LiftAt (bₓ j) (incₐ q) := by
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually ((I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch),
    r.boundaryTensorColumn_basis_arbitrary h D x W (T₊) d,
    r.boundaryReading_liftAt h D x W n d] with q hp hb hl
  obtain ⟨B,hB⟩ := hb
  let L := Lₓ (incₐ q)
  have he := r.boundaryStore_mem_iff h D x W n d (q := incₐ q) q.val.property hp
  let e := L.submoduleMap ((tensorHodgeGrading (T₊) (HodgeAdapter.grading (Qₓ q.val.val))).piece d)
  have heq : Submodule.map L.toLinearMap
      ((tensorHodgeGrading (T₊) (HodgeAdapter.grading (Qₓ q.val.val))).piece d) =
      (Cᵈ).valueSpace (incₐ q) := by
    ext z
    obtain ⟨u,rfl⟩ := L.surjective z
    constructor
    · rintro ⟨v,hv,heq⟩
      have hvu : v = u := L.injective heq
      exact (he u).mpr (hvu ▸ hv)
    · intro hu
      exact ⟨u, (he u).mp hu, rfl⟩
  refine ⟨B.map (e.trans (LinearEquiv.ofEq _ _ heq)), fun j ↦ ⟨?_,hl j⟩⟩
  rw [Basis.map_apply]
  exact congrArg L (hB j)

/-- The forward estimate, unlike the inverse tensor estimate, does not
need unipotence. Here the radius is explicitly the FULL equation. -/
theorem boundaryColumn_slow_full (p : ℤ) (i : Fin (ℓₓ p)) :
    ∀ᶠ z in 𝓝 x, ∀ a : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
      (fun q ↦ hodgeNorm (Qₓ q.val.val) (eₓ p i q.val.val)) := by
  let I := I₀ x
  let C := r.boundaryLift h D x p
  obtain ⟨_,K,_,hK,hb,hs⟩ := GeneralSNC.subpolar_bound I.m.commute I.m.character_unit
    I.m.horiz I.m.hs I.m.hsρ
  filter_upwards [eventually_eventually_nhds.mpr (I.zone_mem I.m.hs), C.A.op.eventually_mem C.mem]
    with z hz hc a
  obtain ⟨b',he⟩ := r.generalChart_equations h D x z hz.self_of_nhds.1
  rw [Slow.offOn_equation_iff D.snc_w_compl.isClosed a b']
  have hn := (punct_nhds Δ z).comp (punctOn_val Δ z W)
  have ht : ∀ᶠ q in punctOn Δ z W, I.t q.val.val ∈ sncSubbox (Aₓ) I.s := by
    filter_upwards [hn.eventually hz] with q hq j
    exact ⟨(hq.2 j).le, ((I.at_off hq.1 q.val.property).1 j).2⟩
  have hk : Slow (punctOn Δ z W) (fun q ↦ b'.radius q.val.val) (fun q ↦ K (I.t q.val.val)) := by
    intro ε hε
    obtain ⟨A,hA,ha⟩ := hs (p := fun q : OffOn Δ W ↦ I.t q.val.val) ht ε hε
    refine ⟨A,hA,?_⟩
    filter_upwards [hn.eventually hz,ha] with q hq haq
    rw [he q.val.val hq.1]
    exact haq
  have hv := (C.vec_hol i hc hz.self_of_nhds.1).continuousAt.norm.tendsto.eventually_lt_const
    (lt_add_one _)
  apply (hk.bounded_mul (b := fun q ↦ ‖C.vec i q.val.val‖) (B := ‖C.vec i z‖ + 1)
    (by positivity) ((hn.eventually hv).mono fun _ h' ↦ h'.le) (Eventually.of_forall fun _ ↦ hK _)).mono
  filter_upwards [ht] with q hq
  rw [mul_comm]
  exact (hodgeNorm_projection _ _ _).trans (hb _ hq _).1

/-- All actual tensor words are slow for the full equation. No loss of
exponent occurs in this direction, even for arbitrarily high tensor powers. -/
theorem boundaryReading_slow_full (j : J₊) :
    ∀ᶠ z in 𝓝 x, ∀ a : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
      (fun q ↦ ‖(Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖) := by
  filter_upwards [(I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch,
    eventually_all.mpr fun i : T₊ ↦ r.boundaryColumn_slow_full h D x W (j.val i).1.val (j.val i).2]
    with z hz hs a
  have ht := punctOn_val Δ z W
  have hp := ht.eventually ((punct_val Δ z).eventually (a.pos D.snc_w_compl.isClosed))
  have ha : ContinuousAt a.radius z := a.holAt_evalFn.continuousAt.norm
  have hu := ha.tendsto.eventually_lt_const (lt_add_one _)
  refine (Slow.fintype_prod (f := fun (i : T₊) q ↦ hodgeNorm (Qₓ q.val.val)
    (eₓ (j.val i).1.val (j.val i).2 q.val.val)) hp (B := a.radius z + 1)
    (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
    (ht.eventually ((punct_nhds Δ z).eventually (hu.mono fun _ h' ↦ h'.le)))
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun i ↦ hs i a)).mono ?_
  filter_upwards [ht.eventually ((punct_nhds Δ z).eventually ((I₀ x).C.open_patch.eventually_mem hz))]
    with q hq
  rw [boundaryReading, r.boundaryStore_metric h D x W n d (q := incₐ q) q.val.property hq,
    boundaryTensorColumn, tensorHodgeNorm_tprod]
  exact le_rfl

open private punctured_near from DengFilteredBoundaryBasis

/-- Equality on the dense full complement detects equality of the actual
active-boundary germs. Only the Hodge norm of the difference is continuous;
the pointwise storage chart itself need not be continuous. -/
theorem degreeReadings_eq_of_full (hw : IsOpen W) {s t : OffOn Δₐ W → E₊}
    (hs : ∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt s p)
    (ht : ∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt t p)
    (he : ∀ᶠ q in punctOn Δ x W, s (incₐ q) = t (incₐ q)) :
    s =ᶠ[punctOn Δₐ x W] t := by
  let f := fun p ↦ ‖(Cᵈ).metric p ((s - t) p)‖
  have hd := dense_incl D.snc_w_compl.isClosed D.snc_w_compl.isCartier hw
  have hz : f =ᶠ[punctOn Δₐ x W] (fun _ ↦ 0) := by
    refine eventuallyEq_of_forget D.active_subset_w hd ?_ (Eventually.of_forall fun _ ↦ continuousAt_const) ?_
    · filter_upwards [hs,ht] with p hp hq
      apply r.degreeReadings_continuousAt_norm h D n d p (s := s - t)
      intro i hi
      obtain ⟨u,hu,hu'⟩ := hp i hi
      obtain ⟨v,hv,hv'⟩ := hq i hi
      refine ⟨u - v, fun l ↦ ?_, ?_⟩
      · simp only [Pi.sub_apply, map_sub]; exact (hu l).sub (hv l)
      filter_upwards [hu',hv'] with q h₁ h₂ h'
      simp only [Pi.sub_apply,map_sub,(h₁ h').2,(h₂ h').2]
      exact ⟨Submodule.sub_mem _ (h₁ h').1 (h₂ h').1, trivial⟩
    · filter_upwards [he] with q hq
      change ‖(Cᵈ).metric (incₐ q) (s (incₐ q) - t (incₐ q))‖ = 0
      rw [hq, sub_self, map_zero, norm_zero]
  filter_upwards [hz] with p hp
  exact sub_eq_zero.mp ((map_eq_zero_iff _
    (tensorHodgeCoords (((r.positiveCocycle h D).anchor p.val).patch.flag p.val.val) (T₊)).injective).mp
    (norm_eq_zero.mp hp))

/-- Removal at an omitted point in the *actual* graded-bundle chart.
The input is tested only on the smaller complement; even the slow estimate
can be taken for the larger divisor there. -/
private theorem degreeReadings_remove_at (hw : IsOpen W) (p : OffOn Δₐ W)
    (s : OffOn Δₐ W → E₊)
    (hs : ∀ᶠ q in punctOn Δ p.val.val W, (Cᵈ).LiftAt s (incₐ q))
    (hb : ∀ a : Equation Δ p.val.val, Slow (punctOn Δ p.val.val W) (fun q ↦ a.radius q.val.val)
      (fun q ↦ ‖(Cᵈ).metric (incₐ q) (s (incₐ q))‖)) :
    ∃ t, (∀ᶠ u in 𝓝 p, (Cᵈ).LiftAt t u) ∧
      ∀ᶠ q in punctOn Δ p.val.val W, t (incₐ q) = s (incₐ q) := by
  obtain ⟨m,A,L,hc⟩ := r.degreeReadings_chart h D n d p
  let T := fun u ↦ ((Cᵈ).metric u).comp (L u)
  have hi : Function.Injective (T p) := by
    have hm : Function.Injective ((Cᵈ).metric p) :=
      (tensorHodgeCoords (((r.positiveCocycle h D).anchor p.val).patch.flag p.val.val) (T₊)).injective
    exact hm.comp (Function.LeftInverse.injective (g := A p) hc.self_of_nhds.1)
  have ht (v : Cn m) : ContinuousAt (fun u ↦ ‖T u v‖) p :=
    r.degreeReadings_continuousAt_norm h D n d p (s := fun u ↦ L u v)
      ((hc.self_of_nhds.2.2.2.2 (fun _ ↦ v)).mpr (fun _ ↦ regAt_const))
  obtain ⟨K,hK,hk⟩ := BoundaryMetric.local_inverse T hi ht
  have hf : Tendsto (incₐ) (punctOn Δ p.val.val W) (𝓝 p) := by
    rw [← FilteredReadings.punctOn_eq_nhds_off]
    exact punctOn_forget D.active_subset_w _ _
  let c := fun (i : Fin m) (q : OffOn Δ W) ↦ A (incₐ q) (s (incₐ q)) i
  have extc (i : Fin m) : ∃ g : HolOs p.val.val,
      ∀ᶠ q in punctOn Δ p.val.val W, g.rep q.val.val = c i q := by
    refine (Slow.existsUnique_snc D.snc_w_compl hw p.property (f := c i) ?_ ?_).exists
    · filter_upwards [hf.eventually hc,hs] with q hq hs'
      exact (((hq.2.2.2.1 s).mp hs').2 i).comp (OffOn.hol_forget D.active_subset_w q)
    · intro a
      refine ((hb a).bounded_mul (b := fun _ ↦ K) hK (Eventually.of_forall fun _ ↦ le_rfl)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)).mono ?_
      filter_upwards [hf.eventually hc,hf.eventually hk,hs] with q hq hqk hs'
      have he := hqk (A (incₐ q) (s (incₐ q)))
      dsimp only [T,LinearMap.comp_apply] at he
      rw [hq.2.1 _ hs'.mem_valueSpace] at he
      exact (norm_le_pi_norm (A (incₐ q) (s (incₐ q))) i).trans he
  choose g hg using extc
  let a := fun (u : OffOn Δₐ W) i ↦ (g i).rep u.val.val
  refine ⟨fun u ↦ L u (a u),?_,?_⟩
  · filter_upwards [hc,(hol_val_val p).continuousAt.eventually
      (eventually_all.mpr fun i ↦ (g i).holAt_rep.eventually)] with u hu hu'
    exact (hu.2.2.2.2 a).mpr fun i ↦ (hu' i).comp (f := fun q : OffOn Δₐ W ↦ q.val.val)
      (x := u) (hol_val_val u)
  · filter_upwards [hf.eventually hc,hs,eventually_all.mpr hg] with q hq hs' hq'
    have he : a (incₐ q) = A (incₐ q) (s (incₐ q)) := funext hq'
    rw [he]
    exact hq.2.1 _ hs'.mem_valueSpace

/-- Pointwise choices of removable germs agree on overlaps by equality on
the full complement. The resulting active germ is unique; the values stored
on the omitted components are not obtained by evaluating `logBranch` at 0. -/
theorem degreeReadings_remove_omitted (hw : IsOpen W) (s : OffOn Δₐ W → E₊)
    (hs : ∀ᶠ q in punctOn Δ x W, (Cᵈ).LiftAt s (incₐ q))
    (hb : ∀ᶠ z in 𝓝 x, ∀ a : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
      (fun q ↦ ‖(Cᵈ).metric (incₐ q) (s (incₐ q))‖)) :
    ∃ t, (∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt t p) ∧
      (∀ᶠ q in punctOn Δ x W, t (incₐ q) = s (incₐ q)) ∧
      ∀ v, (∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt v p) →
        (∀ᶠ q in punctOn Δ x W, v (incₐ q) = s (incₐ q)) → v =ᶠ[punctOn Δₐ x W] t := by
  have hn := (punct_nhds Δₐ x).comp (punctOn_val Δₐ x W)
  have hh := (hn.eventually ((punctured_near hs).and hb)).mono fun p hp ↦
    r.degreeReadings_remove_at h D W n d hw p s hp.1 hp.2
  obtain ⟨u,hu⟩ := Filter.skolem.mp hh
  let t := fun p ↦ u p p
  have hlt : ∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt t p := by
    filter_upwards [hu,hn.eventually (punctured_near hu)] with p hp hp'
    apply hp.1.self_of_nhds.congr
    simp only [Function.comp_apply] at hp'
    rw [FilteredReadings.punctOn_eq_nhds_off] at hp'
    filter_upwards [hp',(hol_val_val p).continuousAt.eventually (punctured_near hp.2),
      hp.1.eventually_nhds] with q hq hq' hq''
    rw [← FilteredReadings.punctOn_eq_nhds_off] at hq''
    have hqu := hq.1
    rw [← FilteredReadings.punctOn_eq_nhds_off] at hqu
    have he := r.degreeReadings_eq_of_full h D q.val.val W n d hw hq'' hqu
      (hq'.and hq.2 |>.mono fun _ h' ↦ h'.1.trans h'.2.symm)
    rw [FilteredReadings.punctOn_eq_nhds_off] at he
    exact he.self_of_nhds
  have het : ∀ᶠ q in punctOn Δ x W, t (incₐ q) = s (incₐ q) := by
    filter_upwards [(punctOn_forget D.active_subset_w x W).eventually hu] with q hq
    have he : ∀ᶠ z in punctOn Δ q.val.val W, u (incₐ q) (incₐ z) = s (incₐ z) := hq.2
    rw [FilteredReadings.punctOn_eq_nhds_off] at he
    exact he.self_of_nhds
  exact ⟨t,hlt,het,fun v hv he ↦ r.degreeReadings_eq_of_full h D x W n d hw hv hlt
    ((he.and het).mono fun _ h' ↦ h'.1.trans h'.2.symm)⟩

/-- In particular the unmodified tensor words always have unique liftable
extensions through the omitted axes, even at a mixed centre. -/
theorem boundaryReading_remove_omitted (hw : IsOpen W) (j : J₊) :
    ∃ t, (∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt t p) ∧
      (∀ᶠ q in punctOn Δ x W, t (incₐ q) = bₓ j (incₐ q)) ∧
      ∀ v, (∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt v p) →
        (∀ᶠ q in punctOn Δ x W, v (incₐ q) = bₓ j (incₐ q)) → v =ᶠ[punctOn Δₐ x W] t :=
  r.degreeReadings_remove_omitted h D x W n d hw (bₓ j)
    ((r.boundaryReading_liftAt h D x W n d).mono fun _ h' ↦ h' j)
    (r.boundaryReading_slow_full h D x W n d j)

/-- Checking the norm only on the dense complement is exact, provided the
*radius* is still the active one. The representative on that complement
need not itself give the right values on the omitted axes. -/
theorem degreeReadings_weight_dense_iff (hw : IsOpen W) {s t : OffOn Δₐ W → E₊}
    (ht : ∀ᶠ p in punctOn Δₐ x W, (Cᵈ).LiftAt t p)
    (he : ∀ᶠ q in punctOn Δ x W, t (incₐ q) = s (incₐ q)) :
    (Cᵈ).Weight t x ↔ ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z,
      Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (s (incₐ q))‖) := by
  constructor
  · intro hwt
    filter_upwards [punctured_near he,hwt.2] with z hz hs a ε hε
    obtain ⟨B,hB,hb⟩ := hs a ε hε
    refine ⟨B,hB,?_⟩
    filter_upwards [hz,(punctOn_forget D.active_subset_w z W).eventually hb] with q hq hq'
    rw [← hq]; exact hq'
  intro hs
  refine ⟨ht,?_⟩
  filter_upwards [punctured_near he,punctured_near ht,hs] with z hz htz hsz a ε hε
  obtain ⟨B,hB,hb⟩ := hsz a ε hε
  let f := fun p ↦ ‖(Cᵈ).metric p (t p)‖
  let g := fun p : OffOn Δₐ W ↦ B * a.radius p.val.val ^ (-ε)
  have hg : ∀ᶠ p in punctOn Δₐ z W, ContinuousAt g p := by
    have hu := punctOn_val Δₐ z W
    filter_upwards [hu.eventually ((punct_val Δₐ z).eventually (a.pos D.active_snc.isClosed)),
      hu.eventually ((punct_nhds Δₐ z).eventually a.holAt_evalFn.eventually)] with p hp ha
    have hr : ContinuousAt (fun q : OffOn Δₐ W ↦ a.radius q.val.val) p :=
      ha.continuousAt.norm.comp (f := fun q : OffOn Δₐ W ↦ q.val.val) (hol_val_val p).continuousAt
    exact continuousAt_const.mul (hr.rpow_const (Or.inl (ne_of_gt hp)))
  have hd := dense_incl D.snc_w_compl.isClosed D.snc_w_compl.isCartier hw
  have hfg : (fun p ↦ max (f p) (g p)) =ᶠ[punctOn Δₐ z W] g := by
    refine eventuallyEq_of_forget D.active_subset_w hd ?_ hg ?_
    · filter_upwards [htz,hg] with p hp hgp
      exact (r.degreeReadings_continuousAt_norm h D n d p hp).max hgp
    · filter_upwards [hz,hb] with q hq hq'
      apply max_eq_right
      change ‖(Cᵈ).metric (incₐ q) (t (incₐ q))‖ ≤ B * a.radius q.val.val ^ (-ε)
      rw [hq]; exact hq'
  exact ⟨B,hB,hfg.mono fun _ h' ↦ max_eq_right_iff.mp h'⟩

/-- This is the exact forward obstruction for these particular tensor words.
There is no unipotence condition or assumption of separation of components. -/
theorem boundaryReading_weight_extension_iff (hw : IsOpen W) (j : J₊) :
    (∃ t, (Cᵈ).Weight t x ∧ ∀ᶠ q in punctOn Δ x W, t (incₐ q) = bₓ j (incₐ q)) ↔
      ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖) := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact (r.degreeReadings_weight_dense_iff h D x W n d hw ht.1 he).mp ht
  intro hb
  obtain ⟨t,ht,he,-⟩ := r.boundaryReading_remove_omitted h D x W n d hw j
  exact ⟨t,(r.degreeReadings_weight_dense_iff h D x W n d hw ht he).mpr hb,he⟩

/-- A missing word is a zero *sheaf* near the centre, not just a zero
fibre on the smaller complement. This includes mixed crossings. -/
theorem degreeReadings_freeAt_no_words (hw : IsOpen W) [IsEmpty (J₊)] :
    (Cᵈ).toMod.FreeAt x (Fin 0) := by
  refine ModSh.freeAt_iff_basis.mpr ⟨Fin.elim0,fun j ↦ Fin.elim0 j,?_⟩
  filter_upwards [punctured_near (r.boundaryReading_liftAt_basis_arbitrary h D x W n d)] with y hy
  have hsub : Subsingleton ((Cᵈ).toMod y) := by
    change Subsingleton ((Cᵈ).stalk y)
    constructor
    rintro ⟨_,s,hs,rfl⟩ ⟨_,t,ht,rfl⟩
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    refine r.degreeReadings_eq_of_full h D y W n d hw hs.1 ht.1 ?_
    have hf := punctOn_forget D.active_subset_w y W
    filter_upwards [hy,hf.eventually hs.1,hf.eventually ht.1] with q hq hsq htq
    obtain ⟨B,_⟩ := hq
    exact congrArg Subtype.val (B.repr.injective (show B.repr ⟨_,hsq.mem_valueSpace⟩ =
      B.repr ⟨_,htq.mem_valueSpace⟩ from Finsupp.ext fun j ↦ isEmptyElim j))
  exact ⟨Basis.empty _, fun j ↦ Fin.elim0 j⟩

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.EffectiveVojta
attribute [local instance] SheetModel.integral SheetModel.smooth SheetModel.proj IsProjective.isProper
local notation "ℛ" => r.degreeReadings h D n d Set.univ
local notation "𝓟" => OffOn Δₐ Set.univ

/-- The count of words is locally constant on the *whole* compactification,
without assuming that the zero-weight sheaf is locally free anywhere on the edge. -/
theorem boundaryWords_locally_constant : IsLocallyConstant
    (fun y : D.Z.ratPt ↦ Fintype.card (r.boundaryWords h D y (T₊) d)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  filter_upwards [punctured_near (r.boundaryReading_liftAt_basis_arbitrary h D y Set.univ n d)]
    with z hz
  have := punctOn_neBot D.snc_w_compl.isClosed D.snc_w_compl.isCartier isOpen_univ (Set.mem_univ z)
  obtain ⟨q,⟨B,-⟩,⟨C,-⟩⟩ := (hz.and
    (r.boundaryReading_liftAt_basis_arbitrary h D z Set.univ n d)).exists
  exact (finrank_eq_card_basis C).symm.trans (finrank_eq_card_basis B)

/-- The count at a mixed crossing equals the dimension at any active-open
point, including points lying on omitted axes. No global `VB` hypothesis. -/
theorem boundaryWords_card_eq_valueSpace (p : 𝓟) :
    Fintype.card (J₊) = finrank ℂ ((ℛ).valueSpace p) := by
  have := ret_ratPt_connected D.Z
  have he := (r.boundaryWords_locally_constant h D n d).apply_eq_of_preconnectedSpace x p.val.val
  refine he.trans ?_
  have hf := r.degreeReadings_freeAt_finrank h D n d p Filter.univ_mem
  have ht := (punct_nhds Δ p.val.val).comp (punctOn_val Δ p.val.val Set.univ)
  have := punctOn_neBot D.snc_w_compl.isClosed D.snc_w_compl.isCartier isOpen_univ
    (Set.mem_univ p.val.val)
  obtain ⟨q,⟨B,-⟩,hq⟩ := ((r.boundaryReading_liftAt_basis_arbitrary h D p.val.val Set.univ n d).and
    (ht.eventually hf.eventually)).exists
  obtain ⟨A⟩ := (r.degreeReadings_freeAt_finrank h D n d (onActive D Set.univ q) Filter.univ_mem).exists_basis
  obtain ⟨C⟩ := hq.exists_basis
  refine (finrank_eq_card_basis B).symm.trans ?_
  simpa using (finrank_eq_card_basis A).symm.trans (finrank_eq_card_basis C)

/-- A failure of local freeness can occur only in degrees occupied at
*every* active-open point. Equivalently one vanishing value space closes all
mixed and all other boundary tests for that actual degree. -/
theorem degreeReadings_freeAt_rank_zero (p : 𝓟) (hp : finrank ℂ ((ℛ).valueSpace p) = 0) :
    (ℛ).toMod.FreeAt x (Fin 0) := by
  have he : IsEmpty (J₊) := Fintype.card_eq_zero_iff.mp
    ((r.boundaryWords_card_eq_valueSpace h D x n d p).trans hp)
  exact r.degreeReadings_freeAt_no_words h D x Set.univ n d isOpen_univ

#print axioms boundaryReading_weight_extension_iff
#print axioms boundaryReading_remove_omitted
#print axioms boundaryReading_slow_full
#print axioms boundaryWords_locally_constant
#print axioms boundaryWords_card_eq_valueSpace
#print axioms degreeReadings_freeAt_rank_zero
#print axioms degreeReadings_eq_of_full
#print axioms degreeReadings_freeAt_no_words
#print axioms boundaryColumn_point_inverse
#print axioms boundaryTensorColumn_basis_arbitrary
#print axioms boundaryReading_liftAt_basis_arbitrary
end SelectedFrame.Restriction
end Positive.Active
end
