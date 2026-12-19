import GenusBarrier40
import GenusTerminal40
import HiggsGrowth

/-! # Terminal determinant: variation of the polarization and a quantitative slope gap

The curvature calculation varies the Kähler form, not the determinant metric.
A finite list of traces detects every failed residual, with a uniform margin.
One-sided growth excludes the negative branch. The independent mixed-integral
window spends part of the original twist on the very same cover; it needs no
singular metric. Neither criterion assumes rank one.
-/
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
open OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ComplexOrder
open private volume_pos mixed_first from DengBaseBigDim
open private projection_curve from DengBigMetric
attribute [local instance] IsProjective.isProper

section Variation
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y] [CompactSpace Y]

/-- Differentiate only scalar integrals. No topology on the space of all forms
is needed, and the order of factors matters before applying graded commutation. -/
private theorem mixed_variation {α : Form Y} (ha : Curvature α) (β : Form Y) (s : ℕ)
    (γ : Form Y) :
    HasDerivAt (fun t : ℝ ↦ (manifoldIntegral ((α + (t : ℂ) • β) ^ (s+1) * γ)).re)
      (((s : ℝ)+1) * (manifoldIntegral (α ^ s * (β * γ))).re) 0 := by
  have step (γ : Form Y) (i : ℕ) (t : ℝ) :
      (manifoldIntegral ((α + (t : ℂ) • β) ^ (i+1) * γ)).re =
        (manifoldIntegral ((α + (t : ℂ) • β) ^ i * (α * γ))).re +
        t * (manifoldIntegral ((α + (t : ℂ) • β) ^ i * (β * γ))).re := by
    rw [pow_succ, mul_assoc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  induction s generalizing γ with
  | zero =>
    simp_rw [step γ 0]
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_add]
    convert (hasDerivAt_const (0 : ℝ) (manifoldIntegral (α * γ)).re).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (manifoldIntegral (β * γ)).re) using 1
    simp
  | succ s ih =>
    simp_rw [step γ (s+1)]
    have hd := (ih (α * γ)).add ((hasDerivAt_id' (0 : ℝ)).mul (ih (β * γ)))
    have ec : β * (α * γ) = α * (β * γ) := by
      rw [← mul_assoc, ← mul_assoc, (show α.HasDeg 2 from ha.type.deg).comm_even (by decide) β]
    have ee : α ^ s * (α * (β * γ)) = α ^ (s+1) * (β * γ) := by rw [pow_succ,mul_assoc]
    simp only [Complex.ofReal_zero,zero_smul,add_zero,zero_mul,one_mul,ec,ee] at hd
    convert hd using 1
    push_cast; ring

private theorem nearby_kaehler (τ : KForm Y) {η : Form Y} (hc : Curvature η)
    (hh : η ∈ τ.harmonic) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ σ : KForm Y, σ.form = τ.form + (t : ℂ) • η := by
  obtain ⟨r,hr,he⟩ := harmonic_radius τ
  have ht : Continuous (fun t : ℝ ↦ t * (t * (τ.metric η η).re)) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (by simpa using hr :
    (0 : ℝ) * (0 * (τ.metric η η).re) < r))] with t ht'
  have hc' := (curvature_kform τ).add (hc.smul t)
  have hp : Strict (τ.form + (t : ℂ) • η) := by
    apply strict_of_cover hc'
    apply he _ (τ.harmonic.smul_mem _ hh)
    rw [LinearMap.map_smulₛₗ τ.metric,LinearMap.smul_apply,map_smul,smul_eq_mul,
      smul_eq_mul,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    exact ht'
  exact ⟨⟨_,hc'.closed,fun e _ hy ↦ hp e _ hy⟩,rfl⟩

variable [PreconnectedSpace Y]

/-- The polar of all Kähler mixed powers has no nonzero vector of trace zero.
Varying the polarization within the harmonic space is already enough. -/
private theorem harmonic_cone_zero {s : ℕ} (hdim : PureDim Y (s+2))
    (τ : KForm Y) (x : Y) {η : Form Y} (c : Curvature η) (hh : η ∈ τ.harmonic)
    (hnn : ∀ σ : KForm Y, 0 ≤ traceDegree σ x η) (hz : traceDegree τ x η = 0) : η = 0 := by
  have hp : τ.Λ η = 0 := by
    have hp' := primitivePart_lower hdim (by omega) τ x c
    simpa only [primitivePart,hz,zero_div,Complex.ofReal_zero,zero_smul,sub_zero,τ.P_self hh] using hp'
  let f := fun t : ℝ ↦ (manifoldIntegral ((τ.form + (t : ℂ) • η) ^ (s+1) * η)).re
  have h0 : f 0 = 0 := by
    have e := trace_mixed (s := s+1) hdim τ x c
    rw [hz,zero_mul,eq_comm,mul_eq_zero] at e
    simpa only [f,Complex.ofReal_zero,zero_smul,add_zero] using e.resolve_left (by positivity)
  have hmin : IsLocalMin f 0 := by
    filter_upwards [nearby_kaehler τ c hh] with t ht
    obtain ⟨σ,e⟩ := ht
    rw [h0,show f t = (manifoldIntegral (σ.form ^ (s+1) * η)).re by rw [e]]
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < ((s+1 : ℕ) : ℝ) + 1)
    rw [← trace_mixed (s := s+1) hdim σ x c]
    exact mul_nonneg (hnn σ) (volume_pos hdim σ x).le
  have hv := hmin.hasDerivAt_eq_zero (mixed_variation (curvature_kform τ) η s η)
  rw [← sq,primitive_square hdim τ c hp,← Complex.ofReal_natCast,← Complex.ofReal_neg,
    Complex.re_ofReal_mul] at hv
  by_contra hn
  have hn' : 0 < (τ.metric η η).re := (Complex.pos_iff.mp (τ.metric_pos hn)).1
  have hf : 0 < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  exact (mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos (neg_neg_of_pos hf) hn')).ne hv

/-- Uniform separation needs just a finite list of test polarizations. The
list works on the entire real curvature space; no positivity of the input
or choice of algebraic generators is required. -/
theorem finite_trace_separation {s : ℕ} (hdim : PureDim Y s) (τ κ : KForm Y) (x : Y) :
    ∃ a : ℝ, 0 < a ∧ ∃ F : Finset (KForm Y), ∀ η ∈ τ.harmonic, Curvature η → η ≠ 0 →
      let t := a * Real.sqrt (τ.metric η η).re
      t < traceDegree κ x η ∨ ∃ σ ∈ F, traceDegree σ x η < -t := by
  classical
  let := τ.normed
  let := τ.ips
  let E := τ.harmonic
  let V : Submodule ℝ E :=
    { carrier := {v : E | Curvature v.val}
      zero_mem' := by
        change Curvature (0 : Form Y)
        simpa using (curvature_kform τ).sub (curvature_kform τ)
      add_mem' := fun {u v} hu hv ↦ Curvature.add hu hv
      smul_mem' := fun r v hv ↦ Curvature.smul hv r }
  let T (σ : KForm Y) : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ traceDegree σ x v.val
      map_add' := by
        intro v w
        change traceDegree σ x (v.val + w.val) = _
        rw [traceDegree,map_add,map_add,value_add,Complex.add_re]; rfl
      map_smul' := by
        intro r v
        change traceDegree σ x ((r : ℂ) • v.val) = r * traceDegree σ x v.val
        rw [traceDegree,map_smul,map_smul,value_smul,Complex.re_ofReal_mul]; rfl }
  let K := Metric.sphere (0 : E) 1 ∩ (V : Set E)
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right V.closed_of_finiteDimensional
  have sep (v : E) (hv : v ∈ K) : 0 < T κ v ∨ ∃ σ : KForm Y, T σ v < 0 := by
    by_contra! hn
    have hz : T κ v = 0 := le_antisymm hn.1 (hn.2 κ)
    have cv : Curvature v.val := hv.2
    have eq (σ : KForm Y) : traceDegree σ x (κ.P v.val) = T σ v := by
      rw [traceDegree,project_twice σ κ cv.closed]; rfl
    have hz' : κ.P v.val = 0 := by
      cases s with
      | zero =>
        exact (show (κ.P v.val).HasDeg 2 from κ.P_deg cv.type.deg).eq_zero_of_dim
          fun y _ ↦ ⟨0,hdim y,by decide⟩
      | succ s =>
        cases s with
        | zero =>
          obtain ⟨u,hu⟩ := projection_curve hdim κ x cv
          have he := primitivePart_scalar hdim one_pos κ x cv hu
          change traceDegree κ x v.val = 0 at hz
          simpa only [primitivePart,hz,zero_div,Complex.ofReal_zero,zero_smul,sub_zero] using he
        | succ s =>
          have cp : Curvature (κ.P v.val) := ⟨κ.d_harmonic (κ.P_mem _),
            ⟨κ.P_deg cv.type.deg,κ.P_hdeg cv.type.hdeg⟩,by rw [← κ.P_bar,cv.real]⟩
          exact harmonic_cone_zero hdim κ x cp (κ.P_mem _)
            (fun σ ↦ by rw [eq]; exact hn.2 σ) (by rw [eq]; exact hz)
    have e := project_twice τ κ cv.closed
    rw [hz',map_zero,τ.P_self v.property] at e
    have he : v = 0 := Subtype.ext e.symm
    have hu := hv.1
    simp [he] at hu
  let I := KForm Y × {t : ℝ // 0 < t}
  let U (i : I) := {v : E | i.2.val < T κ v} ∪ {v : E | T i.1 v < -i.2.val}
  have ho (i : I) : IsOpen (U i) :=
    (isOpen_lt continuous_const (T κ).continuous_of_finiteDimensional).union
      (isOpen_lt (T i.1).continuous_of_finiteDimensional continuous_const)
  have hc : K ⊆ ⋃ i, U i := by
    intro v hv
    rcases sep v hv with ht | ⟨σ,ht⟩
    · exact Set.mem_iUnion.mpr ⟨(κ,⟨_,half_pos ht⟩),Or.inl (half_lt_self ht)⟩
    · exact Set.mem_iUnion.mpr ⟨(σ,⟨_,half_pos (neg_pos.mpr ht)⟩),
        Or.inr (lt_neg.mpr (half_lt_self (neg_pos.mpr ht)))⟩
  obtain ⟨J,hJ⟩ := hk.elim_finite_subcover U ho hc
  let P := J.image (fun i ↦ i.2.val)
  have hpos (u : ℝ) (hu : u ∈ (P : Set ℝ)) : 0 < u := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact i.2.property
  obtain ⟨a,ha,hlo⟩ := P.finite_toSet.isCompact.exists_forall_le' continuous_id.continuousOn hpos
  refine ⟨a,ha,J.image Prod.fst,fun η hη c hne ↦ ?_⟩
  let v : E := ⟨η,hη⟩
  have hnorm : Real.sqrt (τ.metric η η).re = ‖v‖ := by
    change _ = ‖η‖
    rw [← show ‖η‖ ^ 2 = (τ.metric η η).re by rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl,
      Real.sqrt_sq (norm_nonneg _)]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr (fun he ↦ hne (congrArg Subtype.val he))
  have hm : ‖v‖⁻¹ • v ∈ K := by
    refine ⟨?_,V.smul_mem _ (show v ∈ V from c)⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hv'.ne']
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hJ hm)
  have hle : a ≤ i.2.val := hlo _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  dsimp only
  rw [hnorm]
  rcases hu with hu | hu
  · change i.2.val < T κ (‖v‖⁻¹ • v) at hu
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,lt_div_iff₀ hv'] at hu
    exact Or.inl ((mul_le_mul_of_nonneg_right hle hv'.le).trans_lt hu)
  · change T i.1 (‖v‖⁻¹ • v) < -i.2.val at hu
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,div_lt_iff₀ hv',neg_mul] at hu
    exact Or.inr ⟨i.1,Finset.mem_image.mpr ⟨i,hi,rfl⟩,
      hu.trans_le (neg_le_neg (mul_le_mul_of_nonneg_right hle hv'.le))⟩

/-- On the polar of the Kähler mixed powers a single trace controls the
harmonic norm even if the measuring and testing polarizations differ. -/
theorem harmonic_cone_bound {s : ℕ} (hdim : PureDim Y (s+2)) (τ κ : KForm Y) (x : Y) :
    ∃ a : ℝ, 0 < a ∧ ∀ η ∈ τ.harmonic, Curvature η →
      (∀ σ : KForm Y, 0 ≤ traceDegree σ x η) →
      a * (τ.metric η η).re ≤ traceDegree κ x η ^ 2 := by
  obtain ⟨a,ha,F,hF⟩ := finite_trace_separation hdim τ κ x
  refine ⟨a^2,by positivity,fun η hη c hnn ↦ ?_⟩
  by_cases hz : η = 0
  · rw [hz,map_zero]; simpa using sq_nonneg (traceDegree κ x 0)
  rcases hF η hη c hz with h | ⟨σ,_,h⟩
  · have he := pow_le_pow_left₀ (by positivity) h.le 2
    rwa [mul_pow,Real.sq_sqrt (Complex.pos_iff.mp (τ.metric_pos hz)).1.le] at he
  · exact (not_lt_of_ge (hnn σ) (lt_of_lt_of_le h (neg_nonpos.mpr (by positivity)))).elim

/-- Hodge-index deficit, computed from the input curvature itself.
In dimension `s+2` this uses the unnormalized mixed integrals. -/
def mixedLoss (κ : KForm Y) (s : ℕ) (ξ : Form Y) : ℝ :=
  (manifoldIntegral (κ.form ^ (s+1) * ξ)).re ^ 2 -
    (manifoldIntegral (κ.form ^ (s+2))).re * (manifoldIntegral (κ.form ^ s * ξ ^ 2)).re

end Variation

variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
  {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ} {s : ℕ}

/-- At trace zero, the first variation of the mixed mass must vanish.
Its derivative in the projected curvature direction is a negative multiple
of the squared norm. This rules out any nonzero primitive direction, with
no restriction on the dimension of the algebraic class space. -/
theorem SlowAtEdge.projection_zero_of_trace_zero (hs : SlowAtEdge D A φ)
    (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hdim : PureDim Z.ratPt (s+2)) (τ : KForm Z.ratPt) (x : Z.ratPt) {ξ : Form Z.ratPt}
    (hm : (frames (Z.holLine cxPt A)).HasMetric ξ) (hz : traceDegree τ x ξ = 0) :
    τ.P ξ = 0 := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have hη := hasMetric_projection τ hm
  apply harmonic_cone_zero hdim τ x hη.choose_spec.curvature (τ.P_mem _)
    (fun σ ↦ hs.terminal_trace hd hi hdim σ x hη)
  simpa only [traceDegree,τ.P_self (τ.P_mem ξ)] using hz

/-- On a projective model, the only one-sided weights not already giving
approximation have dimension at least two and strictly positive degree for
*every* Kähler polarization. -/
theorem SlowAtEdge.strict_trace_of_failure (hs : SlowAtEdge D A φ)
    (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hbad : ¬ Approximable A) (τ : KForm Z.ratPt) (x : Z.ratPt) {ξ : Form Z.ratPt}
    (hm : (frames (Z.holLine cxPt A)).HasMetric ξ) :
    2 ≤ cdim x ∧ 0 < traceDegree τ x ξ := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
  have hp : PureDim Z.ratPt (cdim x) := fun y ↦ hasDim_iff.mpr (loc.apply_eq_of_preconnectedSpace y x)
  have h0 := hs.terminal_trace hd hi hp τ x hm
  have hnp : ¬ Semipositive (τ.P ξ) := fun p ↦
    hbad (approximable_of_semipositive Z cxPt (hasMetric_projection τ hm) p)
  cases he : cdim x with
  | zero =>
    rw [he] at hp
    exfalso
    apply hnp
    have hz : τ.P ξ = 0 := (show (τ.P ξ).HasDeg 2 from τ.P_deg hm.choose_spec.curvature.type.deg).eq_zero_of_dim
      fun y _ ↦ ⟨0,hp y,by decide⟩
    rw [hz]; intro n e z hz v hv; simp [flat_apply]
  | succ n =>
    rw [he] at hp
    cases n with
    | zero =>
      obtain ⟨a,ha⟩ := projection_curve hp τ x hm.choose_spec.curvature
      have hb := primitivePart_scalar hp one_pos τ x hm.choose_spec.curvature ha
      rw [primitivePart,sub_eq_zero] at hb
      exfalso
      apply hnp
      rw [hb]; intro m e z hz v hv
      rw [eval_smul,flat_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul,← flat_apply]
      exact mul_nonneg (div_nonneg h0 (Nat.cast_nonneg _)) (posCone_of (strict_kform τ e z hz) v hv).le
    | succ n =>
      refine ⟨by omega, h0.lt_of_ne fun hz ↦ hnp ?_⟩
      rw [hs.projection_zero_of_trace_zero hd hi hp τ x hm hz.symm]
      intro m e z hy v hv; simp [flat_apply]

section Twist
variable {Q H S : Z.X.Line} {R : ℕ}

/-- Spend one fixed power of the big line on a polarization. A failed
residual avoids an entire open cone about the positive ray, translated by
`-R/k`. No trace sign, singular metric, or rank hypothesis is required. -/
theorem residual_shift_gap (hQ : Big Q) (τ : KForm Z.ratPt)
    (hH : (frames (Z.holLine cxPt H)).HasMetric τ.form) :
    ∃ k : ℕ, 0 < k ∧ ∃ r : ℝ, 0 < r ∧
      ∀ (S : Z.X.Line) (R : ℕ), ¬ Big (Q ^ R / S) →
      ∀ ξ : Form Z.ratPt, (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
      ∀ u : ℝ, 0 < (R : ℝ) / k + u →
        let β := τ.P ξ - (u : ℂ) • τ.form
        r * ((R : ℝ) / k + u)^2 ≤ (τ.metric β β).re := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  obtain ⟨k,hk,he⟩ := hQ.exists_eff_div H
  obtain ⟨r,hr,hu⟩ := harmonic_radius τ
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨k,hk,r,hr,fun S R hbad ξ hm u ht ↦ ?_⟩
  let t := (R : ℝ) / k + u
  let β := τ.P ξ - (u : ℂ) • τ.form
  change 0 < t at ht
  change r * t^2 ≤ (τ.metric β β).re
  by_contra! hlt
  have cb := (hasMetric_projection τ hm).choose_spec.curvature.sub ((curvature_kform τ).smul u)
  have hb : β ∈ τ.harmonic := τ.harmonic.sub_mem (τ.P_mem _) (τ.harmonic.smul_mem _ τ.harmonic_form)
  have hs : Strict (τ.form + (↑t⁻¹ : ℂ) • β) := by
    apply strict_of_cover ((curvature_kform τ).add (cb.smul _))
    apply hu _ (τ.harmonic.smul_mem _ hb)
    rw [LinearMap.map_smulₛₗ τ.metric,LinearMap.smul_apply,map_smul,smul_eq_mul,
      smul_eq_mul,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      ← mul_assoc,← sq,inv_pow,inv_mul_lt_iff₀ (pow_pos ht 2),mul_comm]
    exact hlt
  have hp := (hs.smul ht).smul hk'
  have et : (k : ℝ) * t = R + (k : ℝ) * u := by dsimp only [t]; field_simp
  rw [smul_add (t : ℂ),Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne'),
    smul_add,smul_smul,← Complex.ofReal_mul,et,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast,add_smul,mul_smul] at hp
  have eq : (R : ℂ) • τ.form + (k : ℂ) • (u : ℂ) • τ.form + (k : ℂ) • β =
      (R : ℂ) • τ.form + (k : ℂ) • τ.P ξ := by dsimp only [β]; module
  rw [eq] at hp
  have hb : Big (H ^ R * (S⁻¹)^k) := by
    apply big_of_strict Z cxPt _ hp
    rw [map_mul,map_pow,map_pow]
    exact metric_mul (metric_pow hH R) (metric_pow (hasMetric_projection τ hm) k)
  have hh := hb.mul_eff (he.pow R)
  have ee : H ^ R * (S⁻¹)^k * (Q ^ k / H)^R = (Q ^ R / S)^k := by
    rw [div_pow,div_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm k R]
    simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel_left]
  rw [ee] at hh
  exact hbad (hh.of_pow hk)

/-- Even without a singular metric the harmonic norm has a quadratic gap. -/
theorem residual_norm_gap (hQ : Big Q) (τ : KForm Z.ratPt)
    (hH : (frames (Z.holLine cxPt H)).HasMetric τ.form) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Z.X.Line) (R : ℕ), 0 < R → ¬ Big (Q ^ R / S) →
      ∀ ξ : Form Z.ratPt, (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        c * (R : ℝ)^2 ≤ (τ.metric (τ.P ξ) (τ.P ξ)).re := by
  obtain ⟨k,hk,r,hr,h⟩ := residual_shift_gap hQ τ hH
  refine ⟨r / (k : ℝ)^2,by positivity,fun S R hR hn ξ hm ↦ ?_⟩
  have he := h S R hn ξ hm 0 (by positivity)
  simp only [add_zero, Complex.ofReal_zero, zero_smul, sub_zero, div_pow] at he
  simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using he

/-- A finite, entirely linear obstruction with no boundary or singular
weight hypotheses. All tests and the margin are fixed before the line and
rank are given. A failed residual with small degree at the chosen test
must have *negative* degree of size at least `c R` at another fixed test. -/
theorem residual_finite_trace_gap (hQ : Big Q) (κ : KForm Z.ratPt) (x : Z.ratPt) :
    ∃ c : ℝ, 0 < c ∧ ∃ F : Finset (KForm Z.ratPt),
      ∀ (S : Z.X.Line) (R : ℕ), 0 < R → ¬ Big (Q ^ R / S) →
      ∀ ξ : Form Z.ratPt, (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        c * R < traceDegree κ x ξ ∨ ∃ σ ∈ F, traceDegree σ x ξ < -(c * R) := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
  have hp : PureDim Z.ratPt (cdim x) := fun y ↦ hasDim_iff.mpr (loc.apply_eq_of_preconnectedSpace y x)
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := Z.π)
  obtain ⟨ω₀,hω₀⟩ := FS.reference (ι := ι)
  let τ := kform Z cxPt i ω₀
  obtain ⟨_,hH⟩ := FS_properties Z cxPt i hω₀
  obtain ⟨b,hb,hn⟩ := residual_norm_gap hQ τ hH
  obtain ⟨a,ha,F,hF⟩ := finite_trace_separation hp τ κ x
  refine ⟨a * Real.sqrt b,by positivity,F,fun S R hR hbad ξ hm ↦ ?_⟩
  have hnorm := hn S R hR hbad ξ hm
  have hne : τ.P ξ ≠ 0 := by
    intro hz
    simp only [hz,map_zero,Complex.zero_re] at hnorm
    exact hnorm.not_gt (by positivity)
  have hle : a * Real.sqrt b * R ≤ a * Real.sqrt (τ.metric (τ.P ξ) (τ.P ξ)).re := by
    rw [mul_assoc,← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) R),← Real.sqrt_mul hb.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) ha.le
  have eq (σ : KForm Z.ratPt) : traceDegree σ x (τ.P ξ) = traceDegree σ x ξ := by
    rw [traceDegree,project_twice σ τ hm.choose_spec.curvature.closed]; rfl
  rcases hF _ (τ.P_mem ξ) (hasMetric_projection τ hm).choose_spec.curvature hne with ht | ⟨σ,hσ,ht⟩
  · rw [eq] at ht; exact Or.inl (hle.trans_lt ht)
  · rw [eq] at ht; exact Or.inr ⟨σ,hσ,ht.trans_le (neg_le_neg hle)⟩

/-- Uniform in the determinant, its rank, boundary, singular weight and
smooth metric. The testing Kähler form need not be algebraic. -/
theorem residual_trace_gap (hQ : Big Q) (κ : KForm Z.ratPt) (x : Z.ratPt) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Z.X.Line) (R : ℕ), 0 < R → ¬ Big (Q ^ R / S) →
      ∀ (D : Set Z.X) (φ : Z.ratPt → ℝ) (ξ : Form Z.ratPt),
        OAI.NumberTheory.Vojta.Geometry.SNC Z.π D → SlowAtEdge D S⁻¹ φ →
        (∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt S⁻¹)) φ y) →
        (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        2 ≤ cdim x ∧ c * R ≤ traceDegree κ x ξ := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
  have hp : PureDim Z.ratPt (cdim x) := fun y ↦ hasDim_iff.mpr (loc.apply_eq_of_preconnectedSpace y x)
  obtain ⟨a,ha,F,hF⟩ := residual_finite_trace_gap hQ κ x
  refine ⟨a,ha,fun S R hR hn D φ ξ hd hs hi hm ↦ ?_⟩
  have hna : ¬ Approximable S⁻¹ := by
    intro h
    apply hn
    simpa only [pow_one,div_eq_mul_inv] using h.big_mul_pow (hQ.pow hR) 1
  refine ⟨(hs.strict_trace_of_failure hd hi hna κ x hm).1,?_⟩
  rcases hF S R hR hn ξ hm with ht | ⟨σ,_,ht⟩
  · exact ht.le
  · exact (not_lt_of_ge (hs.terminal_trace hd hi hp σ x hm)
      (ht.trans_le (neg_nonpos.mpr (by positivity)))).elim

/-- Simultaneous lower bounds for the slope and the Hodge-index deficit.
The second is quadratic in rank even at a non-algebraic polarization. -/
theorem residual_mixed_gap (hQ : Big Q) (κ : KForm Z.ratPt) (x : Z.ratPt) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Z.X.Line) (R : ℕ), 0 < R → ¬ Big (Q ^ R / S) →
      ∀ (D : Set Z.X) (φ : Z.ratPt → ℝ) (ξ : Form Z.ratPt),
        OAI.NumberTheory.Vojta.Geometry.SNC Z.π D → SlowAtEdge D S⁻¹ φ →
        (∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt S⁻¹)) φ y) →
        (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        2 ≤ cdim x ∧ c * R ≤ traceDegree κ x ξ ∧
          c * (R : ℝ)^2 ≤ mixedLoss κ (cdim x - 2) ξ := by
  obtain ⟨a,ha,ht⟩ := residual_trace_gap hQ κ x
  by_cases hx : 2 ≤ cdim x
  · let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
    let s := cdim x - 2
    have hs : cdim x = s+2 := (Nat.sub_add_cancel hx).symm
    have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
    have hp : PureDim Z.ratPt (s+2) := fun y ↦
      hasDim_iff.mpr ((loc.apply_eq_of_preconnectedSpace y x).trans hs)
    obtain ⟨δ,hδ,_,he⟩ := strict_mixed_test hp κ x
    let V := (manifoldIntegral (κ.form ^ (s+2))).re
    have hv : 0 < V := volume_pos hp κ x
    have hx' : 0 < (cdim x : ℝ) := Nat.cast_pos.mpr (by omega)
    let b := δ * (a / (cdim x : ℝ) * V)^2
    have hb : 0 < b := by unfold b; positivity
    refine ⟨min a b,lt_min ha hb,fun S R hR hn D φ ξ hd hslow hi hm ↦ ?_⟩
    have h := (ht S R hR hn D φ ξ hd hslow hi hm).2
    have ht' := (mul_pos ha (Nat.cast_pos.mpr hR)).trans_le h
    refine ⟨hx,(mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans h,?_⟩
    have hns : ¬ Strict (κ.P ξ) := by
      intro hstrict
      have hsem : Semipositive (κ.P ξ) := fun _ e z hz v hv ↦ (posCone_of (hstrict e z hz) v hv).le
      have hap := approximable_of_semipositive Z cxPt (hasMetric_projection κ hm) hsem
      exact hn (by simpa only [pow_one,div_eq_mul_inv] using hap.big_mul_pow (hQ.pow hR) 1)
    have hle := le_of_not_gt (mt (he ξ hm.choose_spec.curvature ht') hns)
    let I := (manifoldIntegral (κ.form ^ (s+1) * ξ)).re
    have hI : a / (cdim x : ℝ) * V * R ≤ I := by
      rw [show I = traceDegree κ x ξ / (cdim x : ℝ) * V from
        mixed_first (s := s+1) hp κ x hm.choose_spec.curvature]
      rw [show a / (cdim x : ℝ) * V * R = a * R / (cdim x : ℝ) * V by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hx'.le) hv.le
    calc
      _ ≤ b * (R : ℝ)^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = δ * (a / (cdim x : ℝ) * V * R)^2 := by rw [mul_pow,mul_assoc]
      _ ≤ δ * I ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hI 2) hδ.le
      _ ≤ mixedLoss κ s ξ := by unfold I mixedLoss; linarith only [hle]
  · refine ⟨1,one_pos,fun S R hR hn D φ ξ hd hslow hi hm ↦ ?_⟩
    exact (hx (ht S R hR hn D φ ξ hd hslow hi hm).1).elim

/-- A single normalized supporting functional, simultaneously for every
line which dominates the image determinant and for every strict rational
slope. At integral exponents the separation is by *at least one*. -/
theorem residual_separator (hQ : Big Q) (hn : ¬ Big (Q ^ R / S)) :
    ∃ F : NOne Z.X →ₗ[ℝ] ℝ, F (numClass Q) = 1 ∧
      (∀ z ∈ pseudoeffective Z.X, 0 ≤ F z) ∧
      (∀ M : Z.X.Line, Approximable M → 0 ≤ F (numClass M)) ∧
      (R : ℝ) ≤ F (numClass S) ∧
      ∀ M : Z.X.Line, Eff (M / S) → F (numClass S) ≤ F (numClass M) ∧
        ∀ b d : ℕ, b < R * d → F (numClass (Q ^ b / M ^ d)) ≤ -1 := by
  cases subsingleton_or_nontrivial Z.X with
  | inl h => exact (hn (big_of_subsingleton _)).elim
  | inr h =>
    obtain ⟨F,hF,he,hp⟩ := Numerical.separator Z.π hQ hn
    rw [numClass_div Z.π,numClass_pow Z.π,map_sub,map_nsmul,nsmul_eq_mul,hF,mul_one] at he
    have hr := sub_nonpos.mp he
    have ha := fun (M : Z.X.Line) (hm : Approximable M) ↦ Higgs.approx_nonneg Z.π hp hQ hm
    refine ⟨F,hF,hp,ha,hr,fun M hM ↦ ?_⟩
    have hh := ha _ (approximable_of_qEff hM.qEff)
    rw [numClass_div Z.π,map_sub,sub_nonneg] at hh
    refine ⟨hh,fun b d hb ↦ ?_⟩
    rw [numClass_div Z.π,numClass_pow Z.π,numClass_pow Z.π,map_sub,map_nsmul,map_nsmul,
      nsmul_eq_mul,nsmul_eq_mul,hF,mul_one]
    have hbd : (b : ℝ) + 1 ≤ (R : ℝ) * d := by exact_mod_cast Nat.succ_le_of_lt hb
    linarith only [hbd,mul_le_mul_of_nonneg_left (hr.trans hh) (Nat.cast_nonneg (α := ℝ) d)]

/-- In all dimensions the primitive norm is controlled by the Hodge-index
loss; dimensions zero and one have no primitive term to test. -/
private theorem primitive_control (τ : KForm Z.ratPt) (x : Z.ratPt) :
    ∃ a : ℝ, 0 < a ∧ ∀ ξ : Form Z.ratPt, Curvature ξ →
      primitivePart τ x ξ = 0 ∨
      a * (τ.metric (primitivePart τ x ξ) (primitivePart τ x ξ)).re =
        mixedLoss τ (cdim x - 2) ξ := by
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
  have hp : PureDim Z.ratPt (cdim x) := fun y ↦ hasDim_iff.mpr (loc.apply_eq_of_preconnectedSpace y x)
  cases he : cdim x with
  | zero =>
    rw [he] at hp
    refine ⟨1,one_pos,fun ξ c ↦ Or.inl ?_⟩
    have hz : τ.P ξ = 0 := (show (τ.P ξ).HasDeg 2 from τ.P_deg c.type.deg).eq_zero_of_dim
      fun y _ ↦ ⟨0,hp y,by decide⟩
    simp only [primitivePart,hz,he,Nat.cast_zero,div_zero,Complex.ofReal_zero,zero_smul,sub_zero]
  | succ n =>
    rw [he] at hp
    cases n with
    | zero =>
      refine ⟨1,one_pos,fun ξ c ↦ Or.inl ?_⟩
      obtain ⟨a,ha⟩ := projection_curve hp τ x c
      exact primitivePart_scalar hp one_pos τ x c ha
    | succ n =>
      have hv := volume_pos hp τ x
      have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact ⟨_,mul_pos hv hf,fun ξ c ↦ Or.inr (mixed_defect (s := n) hp τ x c).symm⟩

/-- A genuinely open, rank-free window on the original mixed integrals.
The mean curvature can even be negative. No edge metric or sign assumption
on the determinant is used. The output is an effective section with one
full twist left over, not merely numerical nonnegativity. -/
theorem effective_mixed_window (hQ : Big Q) (τ : KForm Z.ratPt)
    (hH : (frames (Z.holLine cxPt H)).HasMetric τ.form) (x : Z.ratPt) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (S : Z.X.Line) (R : ℕ), 0 < R →
      ∀ ξ : Form Z.ratPt, (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ →
        -((R : ℝ) / k) / 2 ≤ traceDegree τ x ξ / (cdim x : ℝ) →
        mixedLoss τ (cdim x - 2) ξ < c * (R : ℝ)^2 →
        ∃ d : ℕ, 0 < d ∧ Eff (Q ^ (R*d-1) / S^d) := by
  obtain ⟨k,hk,r,hr,hgap⟩ := residual_shift_gap hQ τ hH
  obtain ⟨a,ha,hprim⟩ := primitive_control τ x
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  refine ⟨k,hk,a*r / (2*(k : ℝ))^2,by positivity,fun S R hR ξ hm hmean hsmall ↦ ?_⟩
  have hb : Big (Q ^ R / S) := by
    by_contra hn
    let u := traceDegree τ x ξ / (cdim x : ℝ)
    have hle : (R : ℝ) / k / 2 ≤ (R : ℝ) / k + u := by unfold u; linarith only [hmean]
    have ht := lt_of_lt_of_le (by positivity) hle
    have h := hgap S R hn ξ hm u ht
    change r * ((R : ℝ) / k + u)^2 ≤
      (τ.metric (primitivePart τ x ξ) (primitivePart τ x ξ)).re at h
    rcases hprim ξ hm.choose_spec.curvature with hz | he
    · simp only [hz,map_zero,Complex.zero_re] at h
      exact (not_le_of_gt (mul_pos hr (pow_pos ht 2))) h
    apply hsmall.not_ge
    rw [← he]
    calc
      _ = a * (r * ((R : ℝ) / k / 2)^2) := by ring
      _ ≤ a * (r * ((R : ℝ) / k + u)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) hr.le) ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h ha.le
  obtain ⟨d,hd,he⟩ := hb.exists_eff_div Q
  refine ⟨d,hd,?_⟩
  have hp := Nat.mul_pos hR hd
  rw [div_pow,← pow_mul,div_right_comm] at he
  rwa [show R*d = (R*d-1)+1 from (Nat.sub_add_cancel hp).symm,pow_succ,mul_div_cancel_right] at he

#print axioms effective_mixed_window
end Twist
#print axioms residual_mixed_gap
#print axioms residual_shift_gap
#print axioms residual_separator
#print axioms harmonic_cone_bound
#print axioms SlowAtEdge.projection_zero_of_trace_zero
#print axioms SlowAtEdge.strict_trace_of_failure
#print axioms residual_norm_gap
#print axioms residual_trace_gap
#print axioms residual_finite_trace_gap
#print axioms finite_trace_separation
end Positive.Active.Deng.SatSingular
end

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
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
open Filter
section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
open Deng.SatSingular Deng.SmoothMetric OAI.NumberTheory.Vojta.Geometry.Numerical

/-- There is a polarization and a uniform numerical window for all actual
starts on this sheet. Neither the dimension of the algebraic span nor the
existence of a singular metric is assumed. The tests are on a reference
curvature of the inverse of the *saturated* image determinant. -/
theorem terminalSlope_of_mixed_window (x : T.B.Z.ratPt) :
    ∃ τ : KForm T.B.Z.ratPt, ∃ k : ℕ, 0 < k ∧ ∃ c : ℝ, 0 < c ∧
    ((∀ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) →
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) →
      ∀ (hlen : C.p₀ ≤ l) (hv : (C.piece C.p₀).VB),
        let R := T.lastRank B i hi hlen hv
        let S := T.lastSatDet B i hi hlen hv
        ∃ ξ : Form T.B.Z.ratPt, (frames (T.B.Z.holLine cxPt S⁻¹)).HasMetric ξ ∧
          -((R : ℝ) / k) / 2 ≤ traceDegree τ x ξ / (cdim x : ℝ) ∧
          mixedLoss τ (cdim x - 2) ξ < c * (R : ℝ)^2) →
      TerminalSlope (h := h) (T := T) (n := n)) := by
  obtain ⟨ι,_,j,_⟩ := IsProjective.embedding (f := T.B.Z.π)
  obtain ⟨ω₀,hω₀⟩ := FS.reference (ι := ι)
  let τ := kform T.B.Z cxPt j ω₀
  obtain ⟨_,hH⟩ := FS_properties T.B.Z cxPt j hω₀
  obtain ⟨k,hk,c,hc,htest⟩ := effective_mixed_window (Z := T.B.Z) (T.big l (Nat.le_succ l)) τ hH x
  refine ⟨τ,k,hk,c,hc,?_⟩
  intro hwin m hm A f i hi hf
  dsimp only
  intro hw hl hv
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  have hr := T.lastRank_pos B i hi hl hv
  obtain ⟨ξ,hξ,ht,hmix⟩ := hwin m hm A f i hi hf hw hl hv
  obtain ⟨d,hd,he⟩ := htest (T.lastSatDet B i hi hl hv) _ hr ξ hξ ht hmix
  exact ⟨T.lastRank B i hi hl hv * d - 1,d,Nat.sub_lt (Nat.mul_pos hr hd) one_pos,
    approximable_of_qEff he.qEff⟩

#print axioms terminalSlope_of_mixed_window

/-- A failed strict slope on the actual descended blocks. The finite list
and both margins are chosen before extracting the blocks and start. The
linear dichotomy and the dual witness are unconditional; a one-sided
metric also forces a deficit of order rank squared in the chosen polarization. -/
theorem terminalSlope_failure_gap (κ : KForm T.B.Z.ratPt) (x : T.B.Z.ratPt)
    (bad : ¬ TerminalSlope (h := h) (T := T) (n := n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ U : Finset (KForm T.B.Z.ratPt),
    ∃ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      ∃ (hlen : C.p₀ ≤ l) (hv : (C.piece C.p₀).VB),
        let R := T.lastRank B i hi hlen hv
        let S := T.lastSatDet B i hi hlen hv
        let Q := T.B.twist D l
        0 < R ∧
        (∃ Φ : NOne T.B.Z.X →ₗ[ℝ] ℝ, Φ (numClass Q) = 1 ∧
          (∀ z ∈ pseudoeffective T.B.Z.X, 0 ≤ Φ z) ∧
          (∀ M : T.B.Z.X.Line, Approximable M → 0 ≤ Φ (numClass M)) ∧
          (R : ℝ) ≤ Φ (numClass S) ∧
          ∀ b d : ℕ, b < R * d → Φ (numClass (Q ^ b / S ^ d)) ≤ -1) ∧
        (∀ ξ : Form T.B.Z.ratPt, (frames (T.B.Z.holLine cxPt S⁻¹)).HasMetric ξ →
          ε * R < traceDegree κ x ξ ∨ ∃ σ ∈ U, traceDegree σ x ξ < -(ε * R)) ∧
        ∀ (ψ : T.B.Z.ratPt → ℝ) (ξ : Form T.B.Z.ratPt),
          SlowAtEdge Δ S⁻¹ ψ →
          (∀ y : T.B.Z.ratPt, y.val.support ∉ Δ → Good (frames (T.B.Z.holLine cxPt S⁻¹)) ψ y) →
          (frames (T.B.Z.holLine cxPt S⁻¹)).HasMetric ξ →
          2 ≤ cdim x ∧ c * R ≤ traceDegree κ x ξ ∧ c * (R : ℝ)^2 ≤ mixedLoss κ (cdim x - 2) ξ := by
  have hQ := T.big l (Nat.le_succ l)
  obtain ⟨c,hc,hgap⟩ := residual_mixed_gap (Z := T.B.Z) hQ κ x
  obtain ⟨ε,hε,U,hfin⟩ := residual_finite_trace_gap (Z := T.B.Z) hQ κ x
  simp only [TerminalSlope,not_forall] at bad
  obtain ⟨m,hm,A,f,i,hi,hf,hw,hl,hv,hn⟩ := bad
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  let S := T.lastSatDet B i hi hl hv
  let R := T.lastRank B i hi hl hv
  have hr := T.lastRank_pos B i hi hl hv
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  have hb : ¬ Big (T.B.twist D l ^ R / S) := by
    intro hb
    obtain ⟨d,b,hbd,he⟩ := (residual_iff_eff hQ hr).mp hb
    exact hn ⟨b,d,hbd,approximable_of_qEff he.qEff⟩
  obtain ⟨Φ,hΦ,hp,ha,hs,hm'⟩ := residual_separator (Z := T.B.Z) hQ hb
  have he : Eff (S / S) := by rw [div_self']; exact eff_one
  exact ⟨c,hc,ε,hε,U,m,hm,A,f,i,hi,hf,hw,hl,hv,hr,⟨Φ,hΦ,hp,ha,hs,(hm' S he).2⟩,
    hfin S R hr hb,fun ψ ξ ↦ hgap S R hr hb Δ ψ ξ T.B.active_snc⟩

/-- On this *same* rounded order a single separator controls the image,
the saturation, and every nonzero line target of the last exterior power.
The start is the composition through the marked line, not an identification
of that line with the pulled-back twist. -/
theorem rounded_exterior_separator (ho : RoundedOrder (h := h) (T := T) (n := n))
    (bad : ¬ r.HasSheet) :
    ∃ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg) (hi : i ≠ 0),
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      ∃ (hlen : C.p₀ ≤ l) (hv : (C.piece C.p₀).VB),
        let R := T.lastRank B i hi hlen hv
        let I := T.lastImage B i hi hlen hv
        let L := T.lastDet B i hi hlen hv
        let S := T.lastSatDet B i hi hlen hv
        let Q := T.B.twist D l
        0 < R ∧ ∃ Φ : NOne T.B.Z.X →ₗ[ℝ] ℝ, Φ (numClass Q) = 1 ∧
          (∀ z ∈ pseudoeffective T.B.Z.X, 0 ≤ Φ z) ∧
          (∀ M : T.B.Z.X.Line, Approximable M → 0 ≤ Φ (numClass M)) ∧
          (R : ℝ) ≤ Φ (numClass L) ∧ Φ (numClass L) ≤ Φ (numClass S) ∧
          (∀ b d : ℕ, b < R * d → Φ (numClass (Q ^ b / S ^ d)) ≤ -1) ∧
          ∀ M : T.B.Z.X.Line, ∀ v : (I.exterior R).Hom M.toMod, v ≠ 0 →
            Φ (numClass L) ≤ Φ (numClass M) ∧
              ∀ b d : ℕ, b < R * d → Φ (numClass (Q ^ b / M ^ d)) ≤ -1 := by
  obtain ⟨m,hm,A,f,N,j,u,hi,_,_,_,_,hf,_,_,_,_,hl,_,hw,_,_,_,_,hv,_⟩ := ho
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  let i := u.comp j
  have hb : ¬ Big (canonical T.B.Z.π) := fun hbig ↦
    bad ⟨T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
      T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,hbig⟩
  have hn := mt (T.big_of_residual B i hi hl hv) hb
  obtain ⟨Φ,hΦ,hp,ha,hs,hM⟩ := residual_separator (Z := T.B.Z) (T.big l (Nat.le_succ l)) hn
  obtain ⟨hL,hS⟩ := hM _ (T.lastSatDet_div_lastDet B i hi hl hv)
  refine ⟨m,hm,A,f,i,hi,hf,hw,hl,hv,T.lastRank_pos B i hi hl hv,Φ,hΦ,hp,ha,hs,hL,hS,?_⟩
  intro M v hv'
  exact hM M (eff_div_detLine T.B.Z.π (T.lastImage_fp B i hi hl hv).ft
    (r := T.lastRank B i hi hl hv) rfl v hv')

#print axioms terminalSlope_failure_gap
#print axioms rounded_exterior_separator
end
end SelectedFrame.Restriction
end Positive.Active
end
