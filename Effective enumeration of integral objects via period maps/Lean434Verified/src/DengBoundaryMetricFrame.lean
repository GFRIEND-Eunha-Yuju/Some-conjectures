import DengFilteredBoundaryBasis
import DengGraphDegreeFree
import DengGradePatch
import DengTopMetricFrame
import DengGradeNorm
import DengTensorHodgeSplit

/-! # Boundary columns in the actual quotient and tensor Hodge metrics

Use the regular quotient lifts at the centre of a resolved SNC chart. Unipotence
kills the scalar part of the gauge, so the same polynomial in the logarithms
controls columns and inverse coordinates. For tensors the inverse estimate is
on arbitrary sums of distinct words, not just on decomposable vectors.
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

namespace Deng.BoundaryMetric
variable {κ η : Type} [Fintype κ] [Fintype η]

/-- Recover a coordinate by a vector *in the image*. No basis of the
ambient space or lower bound on its orthogonal complement is needed. -/
private theorem dual_vector (e : κ → EuclideanSpace ℂ η) {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ u : κ → ℂ, ‖u‖ ≤ K * ‖∑ j, u j • e j‖) (i : κ) :
    ∃ d : EuclideanSpace ℂ η, ‖d‖ ≤ K ∧ ∀ j, Inner.inner ℂ d (e j) = if i = j then 1 else 0 := by
  let f := Fintype.linearCombination ℂ e
  have hf : f.ker = ⊥ := by
    refine eq_bot_iff.mpr fun u hu ↦ ?_
    have h : ‖u‖ ≤ K * ‖f u‖ := hl u
    rw [LinearMap.mem_ker.mp hu, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  let g : LinearMap.range f →ₗ[ℂ] ℂ := (LinearMap.proj i).comp
    (f.leftInverse.comp (LinearMap.range f).subtype)
  have hg (z : LinearMap.range f) : ‖g z‖ ≤ K * ‖z‖ := by
    obtain ⟨_, u, rfl⟩ := z
    change ‖f.leftInverse (f u) i‖ ≤ K * ‖f u‖
    rw [LinearMap.leftInverse_apply_of_inj hf]
    exact (norm_le_pi_norm u i).trans (hl u)
  let d := (InnerProductSpace.toDual ℂ (LinearMap.range f)).symm (g.mkContinuous K hg)
  refine ⟨d.val, ?_, fun j ↦ ?_⟩
  · change ‖d‖ ≤ K
    rw [show ‖d‖ = ‖g.mkContinuous K hg‖ from LinearIsometryEquiv.norm_map _ _]
    exact g.mkContinuous_norm_le hK hg
  · have he : f (Pi.single j 1) = e j := by
      simp [f, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
    rw [← he]
    have hh := DFunLike.congr_fun ((InnerProductSpace.toDual ℂ (LinearMap.range f)).apply_symm_apply
      (g.mkContinuous K hg)) (f.rangeRestrict (Pi.single j 1))
    rw [InnerProductSpace.toDual_apply_apply] at hh
    refine hh.trans ?_
    change f.leftInverse (f (Pi.single j 1)) i = _
    rw [LinearMap.leftInverse_apply_of_inj hf, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} (Q : Flag M)

/-- Intrinsic coefficient estimate for any subfamily of words. Taking a
subfamily of prescribed total degree does not cost a dimension factor. -/
theorem tensor_inverse (e : κ → V) {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ u : κ → ℂ, ‖u‖ ≤ K * hodgeNorm Q (∑ j, u j • e j))
    {ι : Type} [Fintype ι] [DecidableEq ι] (w : η ↪ (ι → κ)) (u : η → ℂ) :
    ‖u‖ ≤ K ^ Fintype.card ι * tensorHodgeNorm Q
      (∑ j, u j • PiTensorProduct.tprod ℂ (fun i ↦ e (w j i))) := by
  have hb (u : κ → ℂ) : ‖u‖ ≤ K * ‖∑ j, u j • hodgeCoords Q (e j)‖ := by
    simpa only [← norm_hodgeCoords, map_sum, map_smul] using hl u
  choose d hd he using dual_vector (fun j ↦ hodgeCoords Q (e j)) hK hb
  let a (j : η) := hilbertPure (fun i ↦ d (w j i))
  let b (j : η) := hilbertPure (fun i ↦ hodgeCoords Q (e (w j i)))
  have ha (j : η) : ‖a j‖ ≤ K ^ Fintype.card ι := by
    unfold a
    rw [norm_hilbertPure, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hd _)
  have hab (j k : η) : Inner.inner ℂ (a j) (b k) = if j = k then 1 else 0 := by
    simp only [a, b, inner_hilbertPure, he, Finset.prod_boole, Finset.mem_univ, true_implies]
    exact if_congr (funext_iff.symm.trans w.injective.eq_iff) rfl rfl
  simp only [tensorHodgeNorm, map_sum, map_smul, tensorHodgeCoords, LinearEquiv.trans_apply,
    PiTensorProduct.congr_tprod, tensorRealization_tprod]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hK _) (norm_nonneg _))).mpr fun j ↦ ?_
  have hu : Inner.inner ℂ (a j) (∑ k, u k • b k) = u j := by
    simp only [inner_sum, inner_smul_right, hab]
    simp
  exact (congrArg norm hu.symm).le.trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)))

/-- Orthogonal grade projections separate the blocks even if the columns
chosen within each block are far from orthonormal. -/
theorem sum_grades {S : Finset ℤ} {l : ↥S → ℕ} (e : ∀ p : ↥S, Fin (l p) → V)
    (hg : ∀ p i, e p i ∈ Q.grade p.val) (K : ↥S → ℝ) (hK : ∀ p, 0 ≤ K p)
    (hl : ∀ p, ∀ u : Cn (l p), ‖u‖ ≤ K p * hodgeNorm Q (∑ j, u j • e p j))
    (u : (Σ p, Fin (l p)) → ℂ) :
    ‖u‖ ≤ (∑ p, K p) * hodgeNorm Q (∑ j, u j • e j.1 j.2) := by
  let z := ∑ j, u j • e j.1 j.2
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun p _ ↦ hK p)
    (show 0 ≤ hodgeNorm Q z from Real.sqrt_nonneg _))).mpr ?_
  rintro ⟨p,i⟩
  have he : Q.Q p.val z = ∑ j, u ⟨p,j⟩ • e p j := by
    unfold z
    rw [Fintype.sum_sigma, map_sum, Finset.sum_eq_single p]
    · simp only [map_sum, map_smul, Q_on_grade Q _ (hg _ _), ite_true]
    · intro q _ hq
      have hn : p.val ≠ q.val := fun h ↦ hq (Subtype.ext h.symm)
      simp [Q_on_grade Q _ (hg _ _), hn]
    · simp
  refine (norm_le_pi_norm (fun j ↦ u ⟨p,j⟩) i).trans ((hl p _).trans ?_)
  rw [← he]
  exact mul_le_mul (Finset.single_le_sum (fun j _ ↦ hK j) (Finset.mem_univ p))
    (hodgeNorm_projection Q p.val z) (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ ↦ hK j)

private theorem word_bounds {S : Finset ℤ} {l : ↥S → ℕ} (e : ∀ p : ↥S, Fin (l p) → V)
    (hg : ∀ p i, e p i ∈ Q.grade p.val) (K : ↥S → ℝ) (hK : ∀ p, 0 ≤ K p)
    (hb : ∀ p, (∀ i, hodgeNorm Q (e p i) ≤ K p) ∧
      ∀ u : Cn (l p), ‖u‖ ≤ K p * hodgeNorm Q (∑ j, u j • e p j))
    {ι : Type} [Fintype ι] [DecidableEq ι] (w : η ↪ (ι → Σ p, Fin (l p))) :
    let v := fun j ↦ PiTensorProduct.tprod ℂ (fun i ↦ e (w j i).1 (w j i).2)
    (∀ j, tensorHodgeNorm Q (v j) ≤ (∑ p, K p) ^ Fintype.card ι) ∧
    ∀ u : η → ℂ, ‖u‖ ≤ (∑ p, K p) ^ Fintype.card ι * tensorHodgeNorm Q (∑ j, u j • v j) := by
  intro v
  refine ⟨fun j ↦ ?_, tensor_inverse Q (κ := Σ p, Fin (l p)) (fun a ↦ e a.1 a.2)
    (Finset.sum_nonneg fun p _ ↦ hK p) (sum_grades Q (l := l) e hg K hK (fun p ↦ (hb p).2)) w⟩
  unfold v
  rw [tensorHodgeNorm_tprod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦
    ((hb (w j i).1).1 _).trans (Finset.single_le_sum (fun p _ ↦ hK p) (Finset.mem_univ _))

private theorem slow_power {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
    (hD : IsClosed D) (a : Equation D y) {K : κ → OffOn D U → ℝ} (hK : ∀ i q, 0 ≤ K i q)
    (hs : ∀ i, Slow (punctOn D y U) (fun q ↦ a.radius q.val.val) (K i)) (ι : Type) [Fintype ι] :
    Slow (punctOn D y U) (fun q ↦ a.radius q.val.val) (fun q ↦ (∑ i, K i q) ^ Fintype.card ι) := by
  have ht := punctOn_val D y U
  have hp := ht.eventually ((punct_val D y).eventually (a.pos hD))
  have ha : ContinuousAt a.radius y := a.holAt_evalFn.continuousAt.norm
  have hu := ha.tendsto.eventually_lt_const (lt_add_one _)
  have hsum := Slow.sum_of_nonneg_radius (hp.mono fun _ h ↦ h.le) hs
  simpa only [Finset.prod_const, Finset.card_univ] using Slow.fintype_prod
    (f := fun (_ : ι) q ↦ ∑ i, K i q) hp (B := a.radius y + 1)
    (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
    (ht.eventually ((punct_nhds D y).eventually (hu.mono fun _ h ↦ h.le)))
    (fun _ q ↦ Finset.sum_nonneg fun i _ ↦ hK i q) (fun _ ↦ hsum)

/-- All words of a fixed total degree, including the empty word in degree zero. -/
abbrev Words {S : Finset ℤ} (l : ↥S → ℕ) (ι : Type) [Fintype ι] (d : ℤ) :=
  {w : ι → Σ p, Fin (l p) // ∑ i, (w i).1.val = d}

private theorem word_span {S : Finset ℤ} (hs : M.steps ⊆ S) {l : ↥S → ℕ}
    (e : ∀ p : ↥S, Fin (l p) → V)
    (he : ∀ p : ↥S, ∀ v ∈ Q.grade p.val, ∃ u : Cn (l p), ∑ j, u j • e p j = v)
    (ι : Type) [Fintype ι] (d : ℤ) :
    (tensorHodgeGrading ι (HodgeAdapter.grading Q)).piece d ≤
      Submodule.span ℂ (Set.range fun w : Words l ι d ↦
        PiTensorProduct.tprod ℂ (fun i ↦ e (w.val i).1 (w.val i).2)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,v,ha,hv,rfl⟩
  change ∀ i, v i ∈ Q.grade (a i) at hv
  by_cases h : ∀ i, a i ∈ S
  · let p := fun i ↦ (⟨a i,h i⟩ : ↥S)
    choose u hu using fun i ↦ he (p i) (v i) (hv i)
    rw [← funext hu, MultilinearMap.map_sum_finset]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨fun i ↦ ⟨p i,j i⟩,ha⟩,rfl⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : v i = 0 := by
      refine (Q.sum_Q (v i)).symm.trans (Finset.sum_eq_zero fun b hb ↦ ?_)
      have hne : b ≠ a i := fun hba ↦ hi (hba ▸ hs hb)
      rw [Q_on_grade Q b (hv i), ite_eq_right hne]
    rw [MultilinearMap.map_coord_zero _ i hz]
    exact zero_mem _

private theorem basis_of_inverse {ι : Type} [Fintype ι]
    (P : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V)))
    (v : η → PiTensorProduct ℂ (fun _ : ι ↦ V)) (hm : ∀ j, v j ∈ P)
    (hs : P ≤ Submodule.span ℂ (Set.range v)) {K : ℝ}
    (hi : ∀ u : η → ℂ, ‖u‖ ≤ K * tensorHodgeNorm Q (∑ j, u j • v j)) :
    ∃ b : Basis η ℂ P, ∀ j, (b j).val = v j := by
  let e : η → P := fun j ↦ ⟨v j,hm j⟩
  have hl : LinearIndependent ℂ e := by
    apply LinearIndependent.of_comp P.subtype
    change LinearIndependent ℂ v
    refine Fintype.linearIndependent_iff.mpr fun u hu i ↦ ?_
    have h := hi u
    rw [hu, (tensorHodgeNorm_eq_zero_iff Q _).mpr rfl, mul_zero] at h
    exact congrFun (norm_le_zero_iff.mp h) i
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    intro z _
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hs z.property)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨u, Subtype.ext ?_⟩
    change P.subtype (∑ i, u i • e i) = z.val
    rw [map_sum]
    simp only [map_smul]
    exact hu
  exact ⟨Basis.mk hl hsp, fun j ↦ congrArg Subtype.val (Basis.mk_apply hl hsp j)⟩

end Deng.BoundaryMetric

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 250000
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
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open Higgs.Plucker.BaseGauge

namespace BoxMarking
variable {r h a} {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    {m : r.BoxMarking h a φ A ρ s} {δ : ℝ} {p : ℤ} {l : ℕ}

/-- The corrected gauge has zero power loss, in both directions, for a
unipotent box. The regular singular logarithmic correction is essential. -/
theorem unipotent_gauge_logs (hu : m.UnipotentAxes) :
    ∃ (L : ℝ) (d : ℕ), 0 < L ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ v,
      hodgeNorm (m.q (logBranch A t)) (m.gaugeAt (logBranch A t) v) ≤ L * logs A t ^ d * ‖v‖ ∧
      ‖v‖ ≤ L * logs A t ^ d * hodgeNorm (m.q (logBranch A t)) (m.gaugeAt (logBranch A t) v) := by
  have hg : Moderate A ρ (fun t ↦ m.gaugeAt (logBranch A t)) := by
    simp only [gaugeAt, m.fullGauge_eq_logPart_of_unipotent hu]
    exact moderate_logPart _ _ _ _
  exact hodge_logs m.horiz m.hs m.hsρ hg

/-- The *projected* columns have the same logarithmic order as the whole
gauge. Take the minimal representative before estimating inverse coordinates. -/
theorem QuotColumns.projected_logs (X : m.QuotColumns δ p l) (hδ : 0 < δ) (hle : δ ≤ ρ)
    (hu : m.UnipotentAxes) {B : ℝ} (hB : 0 < B) :
    ∃ (L : ℝ) (d : ℕ), 0 < L ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), t ∈ sncBox A δ →
      (∀ j, ‖X.v j t‖ ≤ B) →
      (∀ (u : Cn l) (v : Cn k), (∑ j, u j • X.v j t) - v ∈ m.gauged (p+1) t → ‖u‖ ≤ B * ‖v‖) →
      let Q := m.q (logBranch A t)
      let e := fun j ↦ Q.Q p (m.gaugeAt (logBranch A t) (X.v j t))
      (∀ j, hodgeNorm Q (e j) ≤ L * logs A t ^ d) ∧
      ∀ u : Cn l, ‖u‖ ≤ L * logs A t ^ d * hodgeNorm Q (∑ j, u j • e j) := by
  obtain ⟨C,d,hC,hg⟩ := unipotent_gauge_logs hu
  refine ⟨B*C, d, mul_pos hB hC, ?_⟩
  filter_upwards [hg] with t ht hδt hv hb Q e
  rw [mul_assoc B]
  constructor
  · intro j
    refine (hodgeNorm_projection Q p _).trans ((ht _).1.trans ?_)
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hv j) (mul_nonneg hC.le
      (pow_nonneg (zero_le_one.trans (one_le_logs A t)) d))
  · intro u
    obtain ⟨v,hm,he⟩ := X.grade_representative hδ hle hδt u
    refine (hb u v hm).trans ((mul_le_mul_of_nonneg_left (ht v).2 hB.le).trans_eq ?_)
    rw [he, X.norm_gradeMeter, X.read_at_branch hδ hle hδt, mul_assoc B]
    simp only [map_sum, map_smul, e, Q]
end BoxMarking

/-- Slow along arbitrary approaches, without a comparison between the rates
at which different branches of the divisor are approached. -/
private theorem slow_logs_on_box {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} {X : Type}
    {f : Filter X} {t : X → Cn n} (ht : ∀ᶠ q in f, t q ∈ sncBox A ρ)
    {L : ℝ} (hL : 0 < L) (d : ℕ) :
    Slow f (fun q ↦ ∏ i ∈ A, ‖t q i‖) (fun q ↦ L * logs A (t q) ^ d) := by
  have hs : Slow f (fun q ↦ ∏ i ∈ A, ‖t q i‖) (fun q ↦ logs A (t q) ^ d) := by
    have hr (i : ↥A) : ∀ᶠ q in f, 0 < ‖t q i.val‖ ∧ ‖t q i.val‖ ≤ ρ :=
      ht.mono fun q hq ↦ ⟨norm_pos_iff.mpr ((hq i.val).2 i.property), (hq i.val).1.le⟩
    have eq (q : X) : ∏ i ∈ A, ‖t q i‖ = ∏ i : ↥A, ‖t q i.val‖ :=
      Finset.prod_subtype A (fun _ ↦ Iff.rfl) _
    have eq' (q : X) : logs A (t q) = ∏ i : ↥A, (1 + |Real.log ‖t q i.val‖|) :=
      Finset.prod_subtype A (fun _ ↦ Iff.rfl) (fun i ↦ 1 + |Real.log ‖t q i‖|)
    simp only [eq, eq', ← Finset.prod_pow]
    simpa only [Real.rpow_natCast] using Slow.log_prod
      (r := fun (i : ↥A) q ↦ ‖t q i.val‖) (R := fun _ ↦ ρ) (fun _ ↦ (d : ℝ)) hr
  exact hs.bounded_mul (b := fun _ ↦ L) hL (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun _ ↦ pow_nonneg (zero_le_one.trans (one_le_logs _ _)) d)

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
private theorem tendsto_box (W : Set D.Z.ratPt) :
    Tendsto (fun q : OffOn Δ W ↦ I.t q.val.val) (punctOn Δ x W) (𝓝[I.box] 0) := by
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  have hi := crossing_coord D I.ι I.C
  have hzero : I.t x = 0 := hi.1
  have hh : Tendsto (fun q : OffOn Δ W ↦ I.t q.val.val) (punctOn Δ x W) (𝓝 (I.t x)) :=
    (hi.2.1 I.C.mem_patch).continuousAt.tendsto.comp hn
  rw [hzero] at hh
  refine tendsto_nhdsWithin_iff.mpr ⟨hh, ?_⟩
  filter_upwards [hn.eventually (I.C.open_patch.eventually_mem I.C.mem_patch)] with q hp
  exact (I.at_off hp q.val.property).1
end GeneralChart

variable (x : D.Z.ratPt)
local notation "Aₓ" => normalAxes (GeneralChart.n (I₀ x)) (CrossingChart.dim (GeneralChart.C (I₀ x)))
local notation "zₓ" => fun y ↦ logBranch (Aₓ) (GeneralChart.t (I₀ x) y)

/-- Index size of the actual analytic quotient frame at the fixed centre. -/
abbrev boundaryRank (p : ℤ) := (I₀ x).m.rankAtCenter p - (I₀ x).m.rankAtCenter (p+1)

/-- No rank hypothesis: use the general limit rank theorem in both steps. -/
def boundaryLift (p : ℤ) : r.ChartLift h D x p ((I₀ x).m.rankAtCenter (p+1))
    (r.boundaryRank h D x p) :=
  r.chartLift h D x p ((I₀ x).rankBound_arbitrary (p+1)) ((I₀ x).rankBound_arbitrary p)

abbrev boundaryFlag (y : D.Z.ratPt) := (I₀ x).m.q ((zₓ) y)

/-- Apply the actual box gauge to the regular lift, then take its grade.
Only the values off the divisor near `x` are used. -/
def boundaryColumn (p : ℤ) (i : Fin (r.boundaryRank h D x p)) (y : D.Z.ratPt) : Cn k₀ :=
  (r.boundaryFlag h D x y).Q p ((I₀ x).m.gaugeAt ((zₓ) y) ((r.boundaryLift h D x p).vec i y))

local notation "Qₓ" => r.boundaryFlag h D x
local notation "eₓ" => r.boundaryColumn h D x
local notation "lₓ" => r.boundaryRank h D x
variable (W : Set D.Z.ratPt)

private theorem boundary_logs_slow {L : ℝ} (hL : 0 < L) (d : ℕ) :
    ∀ᶠ z in 𝓝 x, ∀ b : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ b.radius q.val.val)
      (fun q ↦ L * logs (Aₓ) ((I₀ x).t q.val.val) ^ d) := by
  filter_upwards [(I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch] with z hz b
  obtain ⟨a,ha⟩ := r.generalChart_equations h D x z hz
  rw [Slow.offOn_equation_iff (𝒜).snc.isClosed b a]
  have hp := ((punct_nhds Δ z).comp (punctOn_val Δ z W)).eventually
    ((I₀ x).C.open_patch.eventually_mem hz)
  have ht : ∀ᶠ q in punctOn Δ z W, (I₀ x).t q.val.val ∈ (I₀ x).box :=
    hp.mono fun q hq ↦ ((I₀ x).at_off hq q.val.property).1
  intro ε hε
  obtain ⟨B,hB,hb⟩ := slow_logs_on_box (t := fun q : OffOn Δ W ↦ (I₀ x).t q.val.val) ht hL d ε hε
  refine ⟨B,hB,?_⟩
  filter_upwards [hp,hb] with q hq hbq
  rw [ha q.val.val hq]
  exact hbq

/-- The metric estimates on a whole germ of the sheet, at all SNC strata.
Neither a bounded frame nor a bound for an inverse is part of the input. -/
theorem boundaryColumn_bounds (p : ℤ) (hu : (I₀ x).m.UnipotentAxes) :
    ∃ K : OffOn Δ W → ℝ, (∀ q, 0 ≤ K q) ∧
      (∀ᶠ z in 𝓝 x, ∀ b : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ b.radius q.val.val) K) ∧
      ∀ᶠ q in punctOn Δ x W,
        (∀ i, hodgeNorm (Qₓ q.val.val) (eₓ p i q.val.val) ≤ K q) ∧
        ∀ u : Cn (lₓ p), ‖u‖ ≤ K q * hodgeNorm (Qₓ q.val.val) (∑ i, u i • eₓ p i q.val.val) := by
  let I := I₀ x
  let C := r.boundaryLift h D x p
  refine (C.fits_near (I.rankBound_arbitrary (p+1)) (I.rankBound_arbitrary p)).elim fun δ hfit ↦ ?_
  have hδ := hfit.1
  have hle := hfit.2.1
  have hf := hfit.2.2
  refine (C.control_near rfl (I.rankBound_arbitrary (p+1))).elim fun B hctl ↦ ?_
  have hc := hctl.2
  let X := C.quotient hle.le (hf _ le_rfl)
  refine (X.projected_logs hδ hle.le hu hctl.1).elim fun L hlog ↦ hlog.elim fun d hld ↦ ?_
  have hL := hld.1
  have ht := hld.2
  refine ⟨fun q ↦ L * logs (Aₓ) (I.t q.val.val) ^ d,
    fun q ↦ mul_nonneg hL.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) d),
    r.boundary_logs_slow h D x W hL d, ?_⟩
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  have hq := I.tendsto_box W
  let U' := I.zone δ ∩ {y | C.Control B y}
  have hU : U' ∈ 𝓝 x := inter_mem (I.zone_mem hδ) hc
  filter_upwards [hn.eventually hU,hq.eventually ht] with q hp hqt
  let q' : OffOn Δ U' := ⟨q.val,hp⟩
  have ht' := I.zone_off (show U' ⊆ I.zone δ from Set.inter_subset_left) q'
  have hb := C.on_zone hle.le (hf _ le_rfl) (W := U') (B := B)
    (show U' ⊆ I.zone δ from Set.inter_subset_left) (fun _ h ↦ h.2) q'
  have hres := hqt ht' hb.1 hb.2
  have he (i) : X.v i (I.t q.val.val) = C.vec i q.val.val :=
    congrArg (C.vec i) (I.point_coord (y := q.val.val) hp.1.1)
  dsimp only at hres
  simp only [he] at hres
  dsimp only [boundaryColumn, boundaryFlag]
  dsimp only [I, C] at hres
  dsimp only [I]
  with_reducible exact hres

/-- A letter remembers the grade as well as the index in the regular quotient frame. -/
abbrev boundaryLetter (T : Finset ℤ) := Σ p : ↥T, Fin (lₓ p.val)

variable {T : Finset ℤ} {ι η : Type} [Fintype ι] [Fintype η]
local notation "Λₓ" => r.boundaryLetter h D x T

/-- Words in the fixed quotient columns, in the marking at `x`. -/
def boundaryTensorColumn (w : ι → Λₓ) (y : D.Z.ratPt) :
    PiTensorProduct ℂ (fun _ : ι ↦ Cn k₀) :=
  PiTensorProduct.tprod ℂ (fun i ↦ eₓ (w i).1.val (w i).2 y)

local notation "vₓ" => r.boundaryTensorColumn h D x

theorem boundaryTensorColumn_mem (w : ι → Λₓ) (y : D.Z.ratPt) :
    vₓ w y ∈ (tensorHodgeGrading ι (HodgeAdapter.grading (Qₓ y))).piece (∑ i, (w i).1.val) := by
  unfold boundaryTensorColumn
  refine tprod_mem_tensorWeightSpace (p := id) (w := fun i ↦ (w i).1.val) rfl fun i ↦ ?_
  unfold boundaryColumn
  exact (Qₓ y).Q_mem _ _

/-- Both estimates for the actual tensor columns. `w` can enumerate just the
words of one total degree. No power loss accumulates with the tensor order. -/
theorem boundaryTensorColumn_bounds [DecidableEq ι] (hu : (I₀ x).m.UnipotentAxes) (w : η ↪ (ι → Λₓ)) :
    ∃ K : OffOn Δ W → ℝ, (∀ q, 0 ≤ K q) ∧
      (∀ᶠ z in 𝓝 x, ∀ b : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ b.radius q.val.val) K) ∧
      ∀ᶠ q in punctOn Δ x W,
        (∀ j, tensorHodgeNorm (Qₓ q.val.val) (vₓ (w j) q.val.val) ≤ K q) ∧
        ∀ u : η → ℂ, ‖u‖ ≤ K q * tensorHodgeNorm (Qₓ q.val.val)
          (∑ j, u j • vₓ (w j) q.val.val) := by
  let H := fun p : ↥T ↦ r.boundaryColumn_bounds h D x W p.val hu
  let K := fun p ↦ (H p).choose
  have hk : ∀ p q, 0 ≤ K p q := fun p ↦ (H p).choose_spec.1
  refine ⟨fun q ↦ (∑ p, K p q) ^ Fintype.card ι,
    fun q ↦ pow_nonneg (Finset.sum_nonneg fun p _ ↦ hk p q) _, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr fun p ↦ (H p).choose_spec.2.1] with z hz b
    exact BoundaryMetric.slow_power (𝒜).snc.isClosed b hk (fun p ↦ hz p b) ι
  filter_upwards [eventually_all.mpr fun p ↦ (H p).choose_spec.2.2] with q hq
  have hg (p : ↥T) (i : Fin (lₓ p.val)) : eₓ p.val i q.val.val ∈ (Qₓ q.val.val).grade p.val := by
    unfold boundaryColumn
    exact (Qₓ q.val.val).Q_mem _ _
  have hb := BoundaryMetric.word_bounds (Qₓ q.val.val) (S := T) (l := fun p ↦ lₓ p.val)
    (fun p i ↦ eₓ p.val i q.val.val) hg (fun p ↦ K p q) (fun p ↦ hk p q) hq w
  dsimp only at hb
  dsimp only [boundaryTensorColumn]
  with_reducible exact hb

/-- Spanning on the open complement is geometric and does not require unipotence. -/
theorem boundaryColumn_span (p : ℤ) :
    ∀ᶠ q in punctOn Δ x W, ∀ v ∈ (Qₓ q.val.val).grade p,
      ∃ u : Cn (lₓ p), ∑ i, u i • eₓ p i q.val.val = v := by
  let I := I₀ x
  let C := r.boundaryLift h D x p
  refine (C.fits_near (I.rankBound_arbitrary (p+1)) (I.rankBound_arbitrary p)).elim fun δ hfit ↦ ?_
  let X := C.quotient hfit.2.1.le (hfit.2.2 _ le_rfl)
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually (I.zone_mem hfit.1)] with q hp v hv
  let q' : OffOn Δ (I.zone δ) := ⟨q.val,hp⟩
  have ht := I.zone_off (Set.Subset.refl _) q'
  have hq : I.t q.val.val ∈ sncBox (normalAxes I.n I.C.dim) δ := ht
  have he (i) : X.v i (I.t q.val.val) = C.vec i q.val.val :=
    congrArg (C.vec i) (I.point_coord (y := q.val.val) hp.1)
  have hr := (X.projected hfit.1 hfit.2.1.le).read_range (logBranch_mem hq)
  have hm : v ∈ LinearMap.range ((X.projected hfit.1 hfit.2.1.le).read
      (logBranch (normalAxes I.n I.C.dim) (I.t q.val.val))) := by
    rw [hr]
    dsimp only [boundaryFlag] at hv
    dsimp only [I]
    with_reducible exact hv
  refine hm.elim fun u hu ↦ ⟨u, ?_⟩
  rw [X.read_at_branch hfit.1 hfit.2.1.le hq] at hu
  simp only [map_sum, map_smul, he] at hu
  dsimp only [boundaryColumn, boundaryFlag]
  dsimp only [I, C] at hu
  with_reducible exact hu

/-- All possible grades of the marked model. They do not depend on the
point in the punctured patch. -/
abbrev boundarySteps :=
  (r.markedModel h (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀) (I₀ x).m.u).steps

local notation "Sₓ" => r.boundarySteps h D x

/-- Fixed indices for the total grade, chosen once at `x`. -/
abbrev boundaryWords (ι : Type) [Fintype ι] (d : ℤ) :=
  BoundaryMetric.Words (S := Sₓ) (fun p ↦ lₓ p.val) ι d

local notation "Jₓ" => r.boundaryWords h D x

/-- The controlled words exhaust the actual graded fibre; this is not
just independence of a possibly incomplete family of columns. -/
theorem boundaryTensorColumn_basis (hu : (I₀ x).m.UnipotentAxes) (ι : Type) [Fintype ι] (d : ℤ) :
    ∀ᶠ q in punctOn Δ x W,
      ∃ b : Basis (Jₓ ι d) ℂ ((tensorHodgeGrading ι (HodgeAdapter.grading (Qₓ q.val.val))).piece d),
        ∀ j, (b j).val = vₓ j.val q.val.val := by
  let w : Jₓ ι d ↪ (ι → r.boundaryLetter h D x (Sₓ)) := ⟨Subtype.val, Subtype.val_injective⟩
  have hb := r.boundaryTensorColumn_bounds h D x W hu w
  have hs := eventually_all.mpr fun p : ↥(Sₓ) ↦ r.boundaryColumn_span h D x W p.val
  filter_upwards [hb.choose_spec.2.2,hs] with q hh hq
  have hspan := BoundaryMetric.word_span (Qₓ q.val.val) (S := Sₓ) (Finset.Subset.refl _)
    (l := fun p ↦ lₓ p.val) (fun p i ↦ eₓ p.val i q.val.val) hq ι d
  refine BoundaryMetric.basis_of_inverse (Qₓ q.val.val) _ (fun j : Jₓ ι d ↦ vₓ j.val q.val.val)
    (K := hb.choose q) ?_ ?_ hh.2
  · intro j
    have hm := r.boundaryTensorColumn_mem h D x j.val q.val.val
    rw [j.property] at hm
    exact hm
  · dsimp only [boundaryTensorColumn]
    with_reducible exact hspan

/-! ### Transport from the crossing box to the storage gauge

The divisor used by `degreeReadings` can be strictly smaller than the SNC
complement of the original sheet. We make the map of punctured sets explicit.
In particular a bound here is not tacitly a bound at an omitted component. -/

open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
local notation "aₓ" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "E₁" => chartSpace G b F.A F.q F.i₀
local notation "Δₐ" => D.boundary.divisor
local notation "𝒦" => r.positiveCocycle h D
local notation "s₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "w₊" => weight (s₊)
local notation "u₊" => r.graphGradeRanks h
variable (n : ℕ) (d : ℤ)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "E₊" => Flat (sizeAt n (w₊) (u₊)) E₁
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "tₓ" => fun y ↦ crossingOpen D (GeneralChart.ι (I₀ x)) (GeneralChart.C (I₀ x)) (GeneralChart.t (I₀ x) y)

/-- The only monodromies that need testing are the real returns on selected
branches, at the marking radius. In particular omitted axes need no test. -/
def BoundaryMeridians : Prop := ∀ i, ((I₀ x).ι i).val ∈ D.boundary.selected →
  IsNilpotent ((r.axisReturn D (I₀ x).ι (I₀ x).C (I₀ x).m.hs (I₀ x).m.hsρ i).val.toLinearMap -
    1 : Module.End ℝ N₀)

theorem boundary_unipotentAxes (hm : r.BoundaryMeridians h D x) : (I₀ x).m.UnipotentAxes :=
  fun i _ ↦ (r.crossing_unipotent h aₓ D (I₀ x).ι (I₀ x).C (I₀ x).m hm).1 i

/-- The same original point, viewed on the complement of the active divisor. -/
def onActive (q : OffOn Δ W) : OffOn Δₐ W :=
  ⟨⟨q.val.val, fun hq ↦ q.val.property (D.active_subset_w hq)⟩, q.property⟩

/-- Compare the logarithmic marking with an actual flat chart via the fibre,
not by identifying their reference period domains. -/
def boxToFlat (K : 𝓘) (y : D.Z.ratPt) : Cn k₀ ≃ₗ[ℂ] E₁ :=
  (r.markingToFibre aₓ ((I₀ x).m.σ ((zₓ) y))).trans
    (r.markingToFibre K.coord (K.patch.frame ((tₓ) y))).symm

local notation "eF" => r.boxToFlat h D x

theorem boxToFlat_preserves (K : 𝓘) {y : D.Z.ratPt} (hy : y.val.support ∉ Δ)
    (hp : y ∈ (I₀ x).C.patch) (hk : y ∈ K.W) :
    Carries (eF K y) (Qₓ y) (K.patch.flag y) ∧
    ∀ u v, K.model.h (eF K y u) (eF K y v) = (r.markedModel h aₓ (I₀ x).m.u).h u v := by
  obtain ⟨ht,hw⟩ := (I₀ x).at_off hp hy
  have hz := logBranch_mem ht
  have hσ : r.v ((I₀ x).m.σ ((zₓ) y)) = (D.v ≫ π).pt ((tₓ) y) := by
    rw [(I₀ x).m.proj _ hz, logProjection_branch ht]; rfl
  have hK : D.w.pt ((tₓ) y) ∈ K.W := hw.symm ▸ hk
  have hf : (K.patch.flag y).fil = r.markedFil h K.coord (K.patch.frame ((tₓ) y)) :=
    (congrArg (fun z ↦ (K.patch.flag z).fil) hw.symm).trans (K.patch.filtration _ hK)
  have hd : eF K y = ((aₓ).trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀
      (r.frameChange ⟨_, hσ⟩ (K.lift hK)))).trans K.coord.symm := by
    rw [r.frameChange_complex, boxToFlat, markingToFibre, markingToFibre,
      r.coord_eq rfl hσ, r.coord_eq rfl (K.patch.covers hK)]
    rfl
  have hm := r.frameChange_matches h ⟨_,hσ⟩ (K.lift hK)
  constructor
  · intro p v
    rw [hf, boundaryFlag, (I₀ x).m.fil _ hz, hd]
    simp only [markedFil, Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact hm.step p (aₓ v)
  · intro u v
    rw [ResolvedPluckerChart.model, r.markedModel_form, r.markedModel_form,
      K.pairing_at hK, (I₀ x).m.pairing_at hz, hd]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact hm.pair (aₓ u) (aₓ v)

/-- Actual linear change of marking, before passing to tensor powers. -/
theorem boxToFlat_change (K L : 𝓘) {y : D.Z.ratPt} (hy : y.val.support ∉ Δ)
    (hp : y ∈ (I₀ x).C.patch) (hk : y ∈ K.W) (hl : y ∈ L.W) :
    (eF K y).trans (K.change L hk hl) = eF L y := by
  have hw := ((I₀ x).at_off hp hy).2
  have he : K.realChange L hk hl = r.frameChange
      (K.lift (show D.w.pt ((tₓ) y) ∈ K.W from hw.symm ▸ hk))
      (L.lift (show D.w.pt ((tₓ) y) ∈ L.W from hw.symm ▸ hl)) := by
    exact (K.reads_realChange L hk hl).self_of_nhds _ hw |>.choose_spec.choose_spec.symm
  rw [ResolvedPluckerChart.change, he, r.frameChange_complex, boxToFlat, boxToFlat,
    markingToFibre, markingToFibre, markingToFibre]
  dsimp only [ResolvedPluckerChart.lift]
  rw [r.coord_eq rfl (K.patch.covers (show D.w.pt ((tₓ) y) ∈ K.W from hw.symm ▸ hk)),
    r.coord_eq rfl (L.patch.covers (show D.w.pt ((tₓ) y) ∈ L.W from hw.symm ▸ hl))]
  ext v
  simp

section Marking
variable {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
    {M' : Model V'} {Q : Flag M} {Q' : Flag M'} {e : V ≃ₗ[ℂ] V'}

private theorem norm_under_marking [DecidableEq ι] (he : Carries e Q Q') (hs : M.steps = M'.steps)
    (hi : ∀ u v, M'.h (e u) (e v) = M.h u v) (z : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q' (PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap) z) =
      tensorHodgeNorm Q z := by
  have ht (v : V) : ‖((hodgeCoords Q').toLinearMap.comp e.toLinearMap) v‖ = hodgeNorm Q v := by
    change ‖hodgeCoords Q' (e v)‖ = _
    rw [norm_hodgeCoords]
    simp only [hodgeNorm, hodgeSq, Flag.mass, he.graded_projection hi, hi, hs]
  rw [tensorHodgeNorm_eq, tensorHodgeNorm_eq_map Q _ ht, PiTensorProduct.map_comp,
    LinearMap.comp_apply]

private theorem piece_under_marking (he : Carries e Q Q')
    (hi : ∀ u v, M'.h (e u) (e v) = M.h u v) :
    (tensorHodgeGrading ι (HodgeAdapter.grading Q)).piece d ≤
      ((tensorHodgeGrading ι (HodgeAdapter.grading Q')).piece d).comap
        (PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap)) := by
  rw [tensorHodgeGrading_piece, tensorHodgeGrading_piece]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, v, hw, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, PiTensorProduct.map_tprod]
  refine tprod_mem_tensorWeightSpace hw fun i ↦ ?_
  have hm := Q'.Q_mem (w i) (e (v i))
  rw [he.graded_projection hi, Q_on_grade Q _ (show v i ∈ Q.grade (w i) from hv i),
    ite_eq_left rfl] at hm
  exact hm

private theorem piece_iff_marking (he : Carries e Q Q')
    (hi : ∀ u v, M'.h (e u) (e v) = M.h u v) (z : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap) z ∈
        (tensorHodgeGrading ι (HodgeAdapter.grading Q')).piece d ↔
      z ∈ (tensorHodgeGrading ι (HodgeAdapter.grading Q)).piece d := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ piece_under_marking d he hi hz⟩
  have he' : Carries e.symm Q' Q := fun p v ↦ by
    simpa only [LinearEquiv.apply_symm_apply] using (he p (e.symm v)).symm
  have hi' (u v) : M.h (e.symm u) (e.symm v) = M'.h u v := by
    rw [← hi, e.apply_symm_apply, e.apply_symm_apply]
  have hm := piece_under_marking d he' hi' hz
  let L := PiTensorProduct.congr (fun _ : ι ↦ e)
  change L.symm (L z) ∈ (tensorHodgeGrading ι (HodgeAdapter.grading Q)).piece d at hm
  rwa [L.symm_apply_apply] at hm
end Marking

/-- Tensor change from the box marking to the pointwise storage marking. -/
def boundaryStore (q : OffOn Δₐ W) : PiTensorProduct ℂ (fun _ : T₊ ↦ Cn k₀) ≃ₗ[ℂ] E₊ :=
  PiTensorProduct.congr (fun _ : T₊ ↦ eF ((𝒦).anchor q.val) q.val.val)

local notation "Lₓ" => r.boundaryStore h D x W n
local notation "J₊" => Jₓ (T₊) d

/-- Actual sections in the storage type of `degreeReadings` (used initially
on the original punctured chart). -/
def boundaryReading (j : J₊) (q : OffOn Δₐ W) : E₊ :=
  Lₓ q (vₓ j.val q.val.val)

local notation "bₓ" => r.boundaryReading h D x W n d
local notation "incₐ" => onActive D W

/-- The metric used in the sheaf is exactly the box metric, also on sums. -/
theorem boundaryStore_metric {q : OffOn Δₐ W} (hq : q.val.val.val.support ∉ Δ)
    (hp : q.val.val ∈ (I₀ x).C.patch) (z : PiTensorProduct ℂ (fun _ : T₊ ↦ Cn k₀)) :
    ‖(Cᵈ).metric q (Lₓ q z)‖ = tensorHodgeNorm (Qₓ q.val.val) z := by
  let K : 𝓘 := (𝒦).anchor q.val
  have hk : q.val.val ∈ K.domain := (𝒦).mem_anchor q.val
  obtain ⟨he,hi⟩ := r.boxToFlat_preserves h D x K hq hp hk.1
  exact norm_under_marking he rfl hi z

/-- The arbitrary storage anchor cancels on reading in any flat chart. -/
theorem boundaryStore_read (K : 𝓘) {q : OffOn Δₐ W} (hq : q.val.val.val.support ∉ Δ)
    (hp : q.val.val ∈ (I₀ x).C.patch) (hk : q.val.val ∈ K.domain)
    (z : PiTensorProduct ℂ (fun _ : T₊ ↦ Cn k₀)) :
    (r.gradeReadings h D n W).read K q hk (Lₓ q z) =
      PiTensorProduct.map (fun _ : T₊ ↦ (eF K q.val.val).toLinearMap) z := by
  let A : 𝓘 := (𝒦).anchor q.val
  have ha : q.val.val ∈ A.domain := (𝒦).mem_anchor q.val
  have he : (A.change K ha.1 hk.1).toLinearMap.comp (eF A q.val.val).toLinearMap =
      (eF K q.val.val).toLinearMap :=
    congrArg LinearEquiv.toLinearMap (r.boxToFlat_change h D x A K hq hp ha.1 hk.1)
  change PiTensorProduct.map (fun _ : T₊ ↦ (A.change K ha.1 hk.1).toLinearMap)
    (PiTensorProduct.map (fun _ : T₊ ↦ (eF A q.val.val).toLinearMap) z) = _
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, he]

/-- The full graded piece in the box is precisely the value space of the
actual filtered readings, not a subspace obtained by testing fewer charts. -/
theorem boundaryStore_mem_iff {q : OffOn Δₐ W} (hq : q.val.val.val.support ∉ Δ)
    (hp : q.val.val ∈ (I₀ x).C.patch) (z : PiTensorProduct ℂ (fun _ : T₊ ↦ Cn k₀)) :
    Lₓ q z ∈ (Cᵈ).valueSpace q ↔
      z ∈ (tensorHodgeGrading (T₊) (HodgeAdapter.grading (Qₓ q.val.val))).piece d := by
  let K : 𝓘 := (𝒦).anchor q.val
  have hk : q.val.val ∈ K.domain := (𝒦).mem_anchor q.val
  obtain ⟨he,hi⟩ := r.boxToFlat_preserves h D x K hq hp hk.1
  rw [K.degree_mem_iff n hk d, r.boundaryStore_read h D x W n K hq hp hk]
  exact piece_iff_marking d he hi z

/-- On the original punctured sheet the storage columns already give a
basis, for every degree of the actual Griffiths tensor power. -/
theorem boundaryReading_basis (hm : r.BoundaryMeridians h D x) :
    ∀ᶠ q in punctOn Δ x W, ∃ B : Basis (J₊) ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = bₓ j (incₐ q) := by
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually ((I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch),
    r.boundaryTensorColumn_basis h D x W (r.boundary_unipotentAxes h D x hm) (T₊) d] with q hp hb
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
  refine ⟨B.map (e.trans (LinearEquiv.ofEq _ _ heq)), fun j ↦ ?_⟩
  rw [Basis.map_apply]
  exact congrArg L (hB j)

/-- Both bounds with the *actual* `FilteredReadings.metric` and only
selected real meridians as monodromy data. -/
theorem boundaryReading_bounds (hm : r.BoundaryMeridians h D x) :
    ∃ K : OffOn Δ W → ℝ, (∀ q, 0 ≤ K q) ∧
      (∀ᶠ z in 𝓝 x, ∀ b : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ b.radius q.val.val) K) ∧
      ∀ᶠ q in punctOn Δ x W,
        (∀ j, ‖(Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖ ≤ K q) ∧
        ∀ u : J₊ → ℂ, ‖u‖ ≤ K q * ‖∑ j, u j • (Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖ := by
  let w : J₊ ↪ ((T₊) → r.boundaryLetter h D x (Sₓ)) := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨K,hK,hs,hb⟩ := r.boundaryTensorColumn_bounds h D x W (r.boundary_unipotentAxes h D x hm) w
  refine ⟨K,hK,hs,?_⟩
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually ((I₀ x).C.open_patch.eventually_mem (I₀ x).C.mem_patch),hb]
    with q hp hq
  have he := r.boundaryStore_metric h D x W n d (q := incₐ q) q.val.property hp
  constructor
  · intro j
    rw [boundaryReading, he]
    exact hq.1 j
  · intro u
    have hz := he (∑ j : J₊, u j • vₓ j.val q.val.val)
    simp only [map_sum, map_smul] at hz
    exact (hq.2 u).trans_eq (congrArg (fun a : ℝ ↦ K q * a) hz.symm)

#print axioms Deng.BoundaryMetric.tensor_inverse
#print axioms BoxMarking.unipotent_gauge_logs
#print axioms boundaryColumn_bounds
#print axioms boundaryTensorColumn_bounds
#print axioms boundaryTensorColumn_basis
#print axioms boundary_unipotentAxes
#print axioms boxToFlat_preserves
#print axioms boxToFlat_change
#print axioms boundaryStore_metric
#print axioms boundaryStore_read
#print axioms boundaryStore_mem_iff
#print axioms boundaryReading_basis
#print axioms boundaryReading_bounds

end SelectedFrame.Restriction
end Positive.Active
end
