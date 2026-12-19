import DengBaseBigDim
import GenusBalanced40
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped ComplexConjugate ContDiff
namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatPositive Kahler
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Analytic.Form SmoothMetric Scheme.IdealSheafData SelectedFrame.GriffithsPatch
open private edge_data edgeUnit good_frame frame_product from DengSatSingular
open private trace_nonneg from DengBaseBigDim
open private max_off from DengBasePositive
open private relative_continuous from DengVolumeBridge
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
  {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ} {s : ℕ}

/-- A one-sided weight gives a contact point for every smooth reference metric. -/
private theorem terminal_contact (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) {n : ℕ} (hn : 0 < n)
    (τ : KForm Z.ratPt) {η : Form Z.ratPt}
    (hm : (frames (Z.holLine cxPt (boundaryLine D) * Z.holLine cxPt A ^ n)).HasMetric η) :
    ∃ y, 0 ≤ ((τ.Λ η).value y).re := by
  obtain ⟨ψ,hψ⟩ := hm
  obtain ⟨ht,hb⟩ := edge_data hd.isClosed hd.isCartier
  let t := vals (edgeUnit D).val
  let ρ := fun z ↦ lns (t z) + (n : ℝ) * φ z
  let r := fun p : Off D ↦ Real.exp (ρ p.val - ψ p.val)
  have hc : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := relative_continuous hψ ((hi p.val p.property).twist (ht _ p.property) n)
    exact ((h.neg.congr (g := fun z ↦ ρ z - ψ z) (.of_forall fun z ↦ neg_sub _ _)).rexp).comp
      continuous_subtype_val.continuousAt
  have hz (y : Z.ratPt) (hy : y.val.support ∈ D) : Tendsto r (punct D y) (𝓝 0) := by
    obtain ⟨f,a,hf,ha⟩ := hs y hy
    obtain ⟨b,g,hg,he⟩ := hb y
    have hr := b.holAt_evalFn.continuousAt.tendsto.norm
    rw [b.evalFn_zero hd.isClosed hy,norm_zero] at hr
    have hslow := (Slow.equation_iff_of_tendsto (tendsto_id (x := away D y)) hd.isClosed a b _).mp ha
    have hflat := good_frame (frame_product hg hf n)
    have hl := pole_of_slow hf hg (hr.mono_left nhdsWithin_le_nhds) (b.pos hd.isClosed) he hslow hn hflat
    have hlim := hl.atBot_add ((relative_continuous hψ hflat).neg.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z : Z.ratPt | z.val.support ∉ D})))
    have hp : Tendsto (fun z ↦ ρ z - ψ z) (away D y) atBot := by
      apply hlim.congr'; filter_upwards with z; dsimp [ρ,t]; ring
    exact (Real.tendsto_exp_atBot.comp hp).comp tendsto_comap
  obtain ⟨p,hp⟩ := max_off hd hc (fun _ ↦ Real.exp_pos _) hz
  obtain ⟨m,e,hy⟩ := CManifold.exists_dim p.val
  let z := e p.val
  have he : z ∈ e.target := e.map_source hy
  have ep : e.symm z = p.val := e.left_inv hy
  have hoff : (e.symm z).val.support ∉ D := ep.symm ▸ p.property
  refine ⟨e.symm z,trace_nonneg τ he (fun v ↦ ?_)⟩
  let L := frames (Z.holLine cxPt (boundaryLine D) * Z.holLine cxPt A ^ n)
  obtain ⟨f,hf⟩ := L.cover (e.symm z)
  obtain ⟨U,u,hu,du,eu,eq⟩ := hψ _ f hf
  have ht' : Tests U e.symm z := ⟨(e.symm_regAt he).smoothAt,hu⟩
  let a := fun w ↦ (u.value (e.symm w)).re
  have hv : u.value ∘ e.symm =ᶠ[𝓝 z] fun w ↦ (a w : ℂ) := by
    filter_upwards [ht'.eventually] with w hw
    simp only [a,Function.comp_apply,eu _ hw.mem,Complex.ofReal_re]
  have ha : ContDiffAt ℝ ∞ (u.value ∘ e.symm) z :=
    ((u.smoothOn_value hu).comp ht'.smoothAt).contDiffAt
  rw [← eval_restr (β := η) (le := le_top) ht', ← eq, eval_ddbar du he hu,chernEval_congr hv]
  apply chern_contact (f := a) ((Complex.reCLM.contDiff.contDiffAt.comp _ ha).of_le (by simp))
  let γ := fun t : ℂ ↦ z + t • v
  have hγ : HolAt γ 0 := holAt_iff.mpr (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have h₀ : γ 0 = z := by simp [γ]
  have hγ' : HolAt e.symm (γ 0) := h₀.symm ▸ e.symm_regAt he
  have hρ : Good L ρ (e.symm z) := (hi _ hoff).twist (ht _ hoff) n
  have hc' := (hρ f hf).2 _ (hγ'.comp hγ) (congrArg e.symm h₀)
  have ho : IsOpen {q : Z.ratPt | q.val.support ∉ D} := hd.isClosed.isOpen_compl.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have htend : Tendsto (e.symm ∘ γ) (𝓝 0) (𝓝 (e.symm z)) := by
    simpa only [Function.comp_apply,h₀] using (hγ'.comp hγ).continuousAt.tendsto
  apply (hc'.add (Contact.const (ψ p.val - ρ p.val))).mono
  · change ρ (e.symm (γ 0)) - lns (f (e.symm (γ 0))) + _ = (u.value (e.symm (γ 0))).re
    rw [h₀,eu _ hu,Complex.ofReal_re,ep]; unfold lns; ring
  · filter_upwards [htend.eventually (ho.eventually_mem hoff),htend.eventually (U.isOpen.eventually_mem hu)] with w hw hw'
    have hle : ρ (e.symm (γ w)) - ψ (e.symm (γ w)) ≤ ρ p.val - ψ p.val := Real.exp_le_exp.mp (hp ⟨_,hw⟩)
    change ρ (e.symm (γ w)) - lns (f (e.symm (γ w))) + _ ≤ (u.value (e.symm (γ w))).re
    rw [eu (e.symm (γ w)) hw',Complex.ofReal_re]; unfold lns; linarith

/-- The one-sided estimate alone controls every harmonic trace. -/
theorem SlowAtEdge.terminal_trace (hs : SlowAtEdge D A φ)
    (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hdim : PureDim Z.ratPt s) (τ : KForm Z.ratPt) (x : Z.ratPt) {ξ : Form Z.ratPt}
    (hm : (frames (Z.holLine cxPt A)).HasMetric ξ) : 0 ≤ traceDegree τ x ξ := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  obtain ⟨δ,_,hδ⟩ := (frames (Z.holLine cxPt (boundaryLine D))).metric
  by_contra! hneg
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (traceDegree τ x δ / -traceDegree τ x ξ)))).exists
  have h := metric_mul hδ (metric_pow hm n)
  obtain ⟨y,hy⟩ := terminal_contact hd hi hs hn τ (hasMetric_projection τ h)
  rw [← traceDegree_eq hdim τ x y h.choose_spec.curvature] at hy
  have he : traceDegree τ x (δ + (n : ℂ) • ξ) = traceDegree τ x δ + n * traceDegree τ x ξ := by
    simp only [traceDegree,map_add,map_smul,value_add,value_smul,Complex.add_re,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [he] at hy
  linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hb]

/-- No growth bound on the reciprocal and no positivity tests on strata. -/
theorem SlowAtEdge.terminal_approximable_rankOne (hs : SlowAtEdge D A φ)
    (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hdim : PureDim Z.ratPt s) (hdp : 0 < s) (τ : KForm Z.ratPt)
    (hr : finrank ℂ (algebraicSpan Z τ) ≤ 1) : Approximable A := by
  obtain ⟨p⟩ := MetricCocycle.exists_off hd
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := Z.π)
  obtain ⟨ω₀,hω₀⟩ := FS.reference (ι := ι)
  let σ := kform Z cxPt i ω₀
  obtain ⟨_,hB⟩ := FS_properties Z cxPt i hω₀
  obtain ⟨ξ,c,hξ⟩ := (frames (Z.holLine cxPt A)).metric
  obtain ⟨a,he⟩ := projected_algebraic_scalar Z hdim hdp p.val τ σ hr hB hξ
  have ht := hs.terminal_trace hd hi hdim σ p.val hξ
  have hn := div_nonneg ht (Nat.cast_nonneg (α := ℝ) (cdim p.val))
  have hp := primitivePart_scalar hdim hdp σ p.val c he
  rw [primitivePart,sub_eq_zero] at hp
  apply approximable_of_semipositive Z cxPt (hasMetric_projection σ hξ)
  rw [hp]
  intro m e z hz v hv
  rw [eval_smul,flat_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul,← flat_apply]
  exact mul_nonneg hn (posCone_of (strict_kform σ e z hz) v hv).le

#print axioms SlowAtEdge.terminal_trace
#print axioms SlowAtEdge.terminal_approximable_rankOne
end Positive.Active.Deng.SatSingular
end
