import DengSatKernel
import DengMetricModification
import HiggsPluckerFrame

/-! # The sign of the determinant of a terminal Higgs image

Compute the moving quotient Gram determinant on a horizontal disc.  The
central derivative of a lift stays in the same grade because the Higgs
arrow kills its value.  The derivative of the moving orthogonal projection
contributes with the *opposite* polarization sign, in the next higher grade.
Neither a curvature bound nor generation of symmetric powers is an input.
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
namespace Positive.Active.Deng.SatPositive
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
  Q478.Twelve.PolarizedCurvature
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

section Disc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {F : ℂ → Flag M} {p : ℤ} {s : ℂ → V}

/-- A representative for the graded quotient in the fixed complementary
space at the centre. This is *not* orthogonality to the moving filtration. -/
structure Lift (F : ℂ → Flag M) (p : ℤ) (s : ℂ → V) : Prop where
  sec : IsSection (fun z ↦ (F z).fil) 0 p s
  gauge : ∀ᶠ t in 𝓝 (0 : ℂ), (F 0).P (p+1) (s t) = 0

/-- The graph chart produces the required gauge from every holomorphic lift. -/
theorem exists_lift (h : Horizontal (fun z ↦ (F z).fil) 0)
    (hs : IsSection (fun z ↦ (F z).fil) 0 p s) :
    ∃ a, Lift F p a ∧ ∀ᶠ t in 𝓝 (0 : ℂ), (F t).Q p (a t) = (F t).Q p (s t) := by
  let a := fun t ↦ s t - (F 0).graph (F t) (p+1) (s t)
  have hg := h.analyticAt_graph (F 0).mem_hood (p+1)
  have hA := (ContinuousLinearMap.id ℂ (Op V)).analyticAt_bilinear ((F 0).graph (F 0) (p+1), s 0)
  refine ⟨a, ⟨⟨hs.hol.sub (AnalyticAt.comp (f := fun t ↦ ((F 0).graph (F t) (p+1), s t)) hA (hg.prod hs.hol)), ?_⟩, ?_⟩, ?_⟩
  · filter_upwards [hs.mem] with t ht
    exact sub_mem ht ((F t).pos.anti (show p ≤ p+1 by omega) (Flag.graph_mem ..))
  · filter_upwards [h.continuousAt.eventually (F 0).hood_mem_nhds] with t ht
    rw [show a t = _ from rfl, map_sub, Flag.P_graph ht, sub_self]
  · filter_upwards with t
    have hm := (F 0).graph_mem (F t) (p+1) (s t)
    simp only [a, map_sub, Flag.Q, sub_apply, (F t).P_eq hm,
      (F t).P_eq ((F t).pos.anti (show p ≤ p+1 by omega) hm), sub_self, sub_zero]

private lemma Lift.deriv_mem (hs : Lift F p s) (h : Horizontal (fun z ↦ (F z).fil) 0)
    (hk : lowering F 0 1 (s 0) = 0) : fderiv ℂ s 0 1 ∈ (F 0).grade p := by
  have he := DFunLike.congr_fun (graph_derivative_block h p 1) (s 0)
  change fderiv ℂ (fun z ↦ (F 0).graph (F z) p) 0 1 (s 0) =
    lowering F 0 1 ((F 0).Q p (s 0)) at he
  rw [h.fderiv_graph_of_section (F 0).mem_hood hs.sec 1 (s 0) rfl, Flag.graph_self,
    Flag.Q, sub_apply, (F 0).P_eq hs.sec.mem.self_of_nhds,
    hs.gauge.self_of_nhds, sub_zero, hk] at he
  have hd : (fun t ↦ (F 0).P (p+1) (s t)) =ᶠ[𝓝 0] fun _ ↦ 0 := hs.gauge
  have hc := hd.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_comp _ ((F 0).P (p+1)).differentiableAt hs.sec.hol.differentiableAt,
    ((F 0).P (p+1)).fderiv, fderiv_fun_const] at hc
  have hp : (F 0).P (p+1) (fderiv ℂ s 0 1) = 0 := DFunLike.congr_fun hc 1
  have hm := (F 0).Q_mem p (fderiv ℂ s 0 1)
  rwa [Flag.Q, sub_apply, hp, sub_zero, ← sub_eq_zero.mp he] at hm

private lemma projection_eq {B G : Flag M} (hg : G ∈ B.hood) {v : V}
    (hv : B.P p v = 0) {t : ℂ} {R : Op V} (hr : B.graph G p - B.P p = t • R) :
    G.P p v = conj t • G.P p (M.adjoint R v) := by
  apply G.eq_of_h (G.P_mem _ _) (Submodule.smul_mem _ _ (G.P_mem _ _))
  intro w hw
  apply M.symm_iff.mp
  rw [G.P_symm, G.P_eq hw, map_smulₛₗ, LinearMap.smul_apply, G.P_symm, G.P_eq hw,
    M.adjoint_h, starRingEnd_apply, Complex.star_def, starRingEnd_self_apply,
    ← map_smul, ← smul_apply, ← hr,
    sub_apply, Flag.graph_eq hg hw, map_sub, ← B.P_symm, hv]
  simp

private def upper (F : ℂ → Flag M) (p : ℤ) (v : V) : V :=
  (F 0).Q (p+1) (adj M (lowering F 0 1) v)

/-- The moving upper projection is antiholomorphic to first order. -/
private theorem projection_limit (hs : Lift F p s) (h : Horizontal (fun z ↦ (F z).fil) 0) :
    Tendsto (fun t : ℂ ↦ (conj t)⁻¹ • (F t).P (p+1) (s t))
      (𝓝[≠] 0) (𝓝 (upper F p (s 0))) := by
  let q := p+1
  let D := fderiv ℂ (fun z ↦ (F 0).graph (F z) q) 0 1
  let R := fun t : ℂ ↦ t⁻¹ • ((F 0).graph (F t) q - (F 0).P q)
  have hr : Tendsto R (𝓝[≠] 0) (𝓝 D) := by
    have hd := (h.analyticAt_graph (F 0).mem_hood q).differentiableAt.hasFDerivAt
    simpa only [Flag.graph_self, R, D, smul_eq_mul, mul_one, zero_add] using
      (hd.hasLineDerivAt 1).tendsto_slope_zero
  have ht : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) := h.continuousAt.continuousWithinAt
  have hv : Tendsto s (𝓝[≠] 0) (𝓝 (s 0)) := hs.sec.hol.continuousAt.continuousWithinAt
  have ev : Continuous (fun x : Op V × V ↦ x.1 x.2) := continuous_fst.clm_apply continuous_snd
  have ha := (ev.tendsto _).comp (((M.adjoint.continuous.tendsto D).comp hr).prodMk_nhds hv)
  have hp := (ev.tendsto _).comp ((((Flag.continuous_P q).tendsto (F 0)).comp ht).prodMk_nhds ha)
  have he : M.adjoint D (s 0) = upper F p (s 0) := by
    change adj M D.toLinearMap (s 0) = _
    rw [show D.toLinearMap = _ from graph_derivative_block h q 1, adj_block]
    rfl
  have hh : (F 0).P q (M.adjoint D (s 0)) = upper F p (s 0) := by
    rw [he]
    exact (F 0).P_eq ((F 0).Q_mem q _).1
  simp only [Function.comp_def] at hp
  rw [hh] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (F 0).hood_mem_nhds,
    hs.gauge.filter_mono nhdsWithin_le_nhds] with t ht' hg hz
  have ne : t ≠ 0 := ht'
  have heq : (F 0).graph (F t) q - (F 0).P q = t • R t := (smul_inv_smul₀ ne _).symm
  rw [projection_eq hg hz heq, inv_smul_smul₀ (show conj t ≠ 0 by simpa using ne)]

variable {r : ℕ} {u : Fin r → ℂ → V}

/-- Column normalization in the central frame.  The new frame may depend
on the disc and its centre, not on a choice of tangent of the subimage. -/
structure NormalFrame (F : ℂ → Flag M) (p : ℤ) (u : Fin r → ℂ → V) : Prop where
  lift : ∀ i, Lift F p (u i)
  unit : ∀ i j, (sg p : ℂ) * M.h (u i 0) (u j 0) = (1 : Matrix (Fin r) (Fin r) ℂ) i j
  fixed : ∀ i j, ∀ᶠ t in 𝓝 (0 : ℂ), M.h (u i 0) (u j t) = M.h (u i 0) (u j 0)

/-- The metric is computed in `Fᵖ/Fᵖ⁺¹`, not in the constant ambient space. -/
def gram (F : ℂ → Flag M) (p : ℤ) (u : Fin r → ℂ → V) (t : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ (sg p : ℂ) * M.h ((F t).Q p (u i t)) ((F t).Q p (u j t))

theorem NormalFrame.gram_zero (a : NormalFrame F p u) : gram F p u 0 = 1 := by
  ext i j
  simp only [gram, Matrix.of_apply, Flag.Q, sub_apply,
    (F 0).P_eq (a.lift i).sec.mem.self_of_nhds, (F 0).P_eq (a.lift j).sec.mem.self_of_nhds,
    (a.lift i).gauge.self_of_nhds, (a.lift j).gauge.self_of_nhds, sub_zero, a.unit]

private def variation (F : ℂ → Flag M) (p : ℤ) (u : Fin r → ℂ → V) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ (sg p : ℂ) * (M.h (fderiv ℂ (u i) 0 1) (fderiv ℂ (u j) 0 1) -
    M.h (upper F p (u i 0)) (upper F p (u j 0)))

private lemma variation_nonneg (h : Horizontal (fun z ↦ (F z).fil) 0)
    (a : NormalFrame F p u) (hk : ∀ i, lowering F 0 1 (u i 0) = 0) :
    0 ≤ (variation F p u).trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have low := (F 0).grade_nonneg ((a.lift i).deriv_mem h (hk i))
  have high := (F 0).grade_nonneg ((F 0).Q_mem (p+1) (adj M (lowering F 0 1) (u i 0)))
  rw [sg_step, neg_mul] at high
  simp only [Matrix.diag_apply, variation, Matrix.of_apply, Complex.re_ofReal_mul, Complex.sub_re,
    mul_sub]
  rw [sub_eq_add_neg]
  exact add_nonneg low high

private lemma gram_limit (h : Horizontal (fun z ↦ (F z).fil) 0)
    (a : NormalFrame F p u) (i j : Fin r) :
    Tendsto (fun t : ℂ ↦ (gram F p u t i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j) /
      (conj t * t)) (𝓝[≠] 0) (𝓝 (variation F p u i j)) := by
  have hd (i : Fin r) : Tendsto (fun t : ℂ ↦ t⁻¹ • (u i t - u i 0)) (𝓝[≠] 0)
      (𝓝 (fderiv ℂ (u i) 0 1)) := by
    simpa only [smul_eq_mul, mul_one, zero_add] using
      ((a.lift i).sec.hol.differentiableAt.hasFDerivAt.hasLineDerivAt 1).tendsto_slope_zero
  have hc : Continuous (fun v : V × V ↦ M.h v.1 v.2) := M.continuous_h continuous_fst continuous_snd
  have h₁ := (hc.tendsto _).comp ((hd i).prodMk_nhds (hd j))
  have h₂ := (hc.tendsto _).comp ((projection_limit (a.lift i) h).prodMk_nhds
    (projection_limit (a.lift j) h))
  refine ((h₁.sub h₂).const_mul (sg p : ℂ)).congr' ?_
  filter_upwards [(a.lift j).sec.mem.filter_mono nhdsWithin_le_nhds,
    (a.fixed i j).filter_mono nhdsWithin_le_nhds, (a.fixed j i).filter_mono nhdsWithin_le_nhds]
    with t hj hi' hj'
  have hei := M.symm_iff.mp hj'
  have hg : M.h ((F t).Q p (u i t)) ((F t).Q p (u j t)) = M.h (u i t) (u j t) -
      M.h ((F t).P (p+1) (u i t)) ((F t).P (p+1) (u j t)) := by
    rw [(F t).h_Q' _ ((F t).Q_mem p _), Flag.Q, sub_apply, (F t).P_eq hj,
      map_sub, (F t).P_symm, (F t).P_P]
  rw [gram, Matrix.of_apply, hg, ← a.unit i j]
  simp only [Function.comp_apply, map_smulₛₗ, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    RingHom.id_apply, smul_eq_mul, map_inv₀, starRingEnd_self_apply, hei, hi', div_eq_mul_inv, mul_inv_rev]
  ring
end Disc

section Limits
local notation "𝓕" => 𝓝[≠] (0 : ℂ)

private lemma value_limit {g : ℂ → ℂ} {c a : ℂ}
    (h : Tendsto (fun t ↦ (g t - c) / (conj t * t)) 𝓕 (𝓝 a)) : Tendsto g 𝓕 (𝓝 c) := by
  have ht : Tendsto (fun t ↦ t) 𝓕 (𝓝 (0 : ℂ)) := nhdsWithin_le_nhds
  have hz : Tendsto (fun t ↦ conj t * t) 𝓕 (𝓝 0) := by
    simpa using ((Complex.continuous_conj.tendsto _).comp ht).mul ht
  have hm := (h.mul hz).add_const c
  rw [mul_zero, zero_add] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ne : t ≠ 0 := ht'
  rw [div_mul_cancel₀ _ (mul_ne_zero (by simpa using ne) ne), sub_add_cancel]

/-- First variation of a determinant from its individual entries; no choice
of a logarithm of a matrix is needed, even in rank zero. -/
private lemma det_limit {r : ℕ} (G : ℂ → Matrix (Fin r) (Fin r) ℂ) (D : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ i j, Tendsto (fun t ↦ (G t i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j) /
      (conj t * t)) 𝓕 (𝓝 (D i j))) :
    Tendsto (fun t ↦ ((G t).det - 1) / (conj t * t)) 𝓕 (𝓝 D.trace) := by
  let I := (1 : Matrix (Fin r) (Fin r) ℂ)
  have hv (i j) : Tendsto (fun t ↦ G t i j) 𝓕 (𝓝 (I i j)) := value_limit (h i j)
  have diag (s : Finset (Fin r)) : Tendsto (fun t ↦ ((∏ i ∈ s, G t i i) - 1) /
      (conj t * t)) 𝓕 (𝓝 (∑ i ∈ s, D i i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have ha := (h i i).add ((hv i i).mul ih)
      simp only [I, Matrix.one_apply_eq, one_mul] at ha
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      exact ha.congr fun t ↦ by ring
  let w (σ : Equiv.Perm (Fin r)) := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have perm (σ : Equiv.Perm (Fin r)) : Tendsto (fun t ↦ w σ *
      (((∏ i, G t (σ i) i) - ∏ i, I (σ i) i) / (conj t * t))) 𝓕
      (𝓝 (if σ = 1 then D.trace else 0)) := by
    by_cases hs : σ = 1
    · subst σ
      simpa [w,I,Matrix.trace] using diag Finset.univ
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! hn
      exact hs (Equiv.ext hn)
    have h₀ : I (σ i) i = 0 := Matrix.one_apply_ne hi
    have h₁ : I (σ (σ i)) (σ i) = 0 := Matrix.one_apply_ne (fun he ↦ hi (σ.injective he))
    have hrest := tendsto_finsetProd (f := fun j t ↦ G t (σ j) j) (a := fun j ↦ I (σ j) j)
      (Finset.univ.erase i) (fun j _ ↦ hv (σ j) j)
    rw [Finset.prod_eq_zero (f := fun j ↦ I (σ j) j) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩) h₁] at hrest
    have hp := (hrest.mul (h (σ i) i)).const_mul (w σ)
    rw [zero_mul, mul_zero] at hp
    rw [ite_eq_right hs]
    refine hp.congr fun t ↦ ?_
    rw [Finset.prod_eq_zero (f := fun j ↦ I (σ j) j) (Finset.mem_univ i) h₀,
      ← Finset.prod_erase_mul _ (fun j ↦ G t (σ j) j) (Finset.mem_univ i),
      Matrix.one_apply_ne hi, sub_zero, sub_zero, mul_div_assoc]
  have hs := tendsto_finsetSum Finset.univ (fun σ _ ↦ perm σ)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  refine hs.congr fun t ↦ ?_
  rw [← show I.det = 1 from Matrix.det_one, Matrix.det_apply', Matrix.det_apply',
    ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [w, ← mul_sub, mul_div_assoc]

private lemma log_limit {g : ℂ → ℂ} {a : ℂ}
    (h : Tendsto (fun t ↦ (g t - 1) / (conj t * t)) 𝓕 (𝓝 a)) :
    Tendsto (fun t ↦ Real.log ‖g t‖ / ‖t‖ ^ 2) 𝓕 (𝓝 a.re) := by
  have hd := Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hc := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp (value_limit h)
  rw [dslope_same, hd.deriv, inv_one] at hc
  have hl := h.mul hc
  rw [mul_one] at hl
  refine ((Complex.continuous_re.tendsto _).comp hl).congr fun t ↦ ?_
  have hs := sub_smul_dslope Complex.log 1 (g t)
  rw [smul_eq_mul, Complex.log_one, sub_zero] at hs
  change ((g t - 1) / (conj t * t) * dslope Complex.log 1 (g t)).re = _
  rw [div_mul_eq_mul_div, hs, ← Complex.normSq_eq_conj_mul_self, Complex.div_ofReal_re,
    Complex.log_re, Complex.sq_norm]

private lemma rotation (a : ℂ) (ha : a ≠ 0) : Tendsto (fun t ↦ a * t) 𝓕 𝓕 := by
  have ht : Tendsto (fun t ↦ t) 𝓕 (𝓝 (0 : ℂ)) := nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using ht.const_mul a,
    by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero ha ht⟩

private lemma levi_from_log {g : ℂ → ℝ} {a : ℝ} (h₀ : g 0 = 0)
    (h : Tendsto (fun t ↦ g t / ‖t‖ ^ 2) 𝓕 (𝓝 a)) : Tendsto (leviQuotient g) 𝓕 (𝓝 a) := by
  have hm := h.comp (rotation (-1) (by norm_num))
  have hi := h.comp (rotation Complex.I Complex.I_ne_zero)
  have hn := h.comp (rotation (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))
  have ht := ((h.add hm).add (hi.add hn)).div_const 4
  rw [show (a + a + (a + a)) / 4 = a by ring] at ht
  exact ht.congr fun t ↦ by simp only [leviQuotient, Function.comp_apply, neg_mul, one_mul,
    norm_neg, norm_mul, Complex.norm_I, h₀, mul_zero, sub_zero, add_div]

/-- The sign on the determinant of the dual is positive.  This is a local
calculation for arbitrary horizontal variations and arbitrary finite rank. -/
theorem gram_levi_nonneg {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {F : ℂ → Flag M} {p : ℤ} {r : ℕ}
    {u : Fin r → ℂ → V} (h : Horizontal (fun z ↦ (F z).fil) 0) (a : NormalFrame F p u)
    (hk : ∀ i, lowering F 0 1 (u i 0) = 0) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (leviQuotient (fun t ↦ Real.log ‖(gram F p u t).det‖)) 𝓕 (𝓝 b) := by
  refine ⟨_, variation_nonneg h a hk, levi_from_log (by simp [a.gram_zero]) ?_⟩
  exact log_limit (det_limit (gram F p u) (variation F p u) (gram_limit h a))
end Limits

section Curvature
open Kahler
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  {n : ℕ} {e : Analytic.Chart Y (Cn n)} {z : Cn n} {η : Form Y}

/-- The OAI `ddbar` normalization, computed in the actual chart, not an
additional equality demanded of the metric. -/
theorem eval_ddbar {U : TopologicalSpace.Opens Y} {u : Form Y U} (hu : u.HasDeg 0)
    (hz : z ∈ e.target) (hx : e.symm z ∈ U) (v : Cn n) :
    flat ((ddbar u).eval e.symm z) v v =
      chernEval (u.value ∘ e.symm) z v (Complex.I • v) := by
  have ht : Tests U e.symm z := ⟨(e.symm_regAt hz).smoothAt,hx⟩
  have hd := Form.del_add_dbar (Form.dbar u)
  rw [Form.dbar_dbar, add_zero] at hd
  have he (a : Fin 1 → Cn n) :
      (fun y ↦ Ext.eval a ((Form.dbar u).eval e.symm y)) =ᶠ[𝓝 z]
      fun y ↦ Wirtinger.minus (fderiv ℝ (u.value ∘ e.symm) y) (a 0) := by
    filter_upwards [ht.eventually, (e.symm_regAt hz).eventually] with y hy hy'
    rw [← hu.ofFun_value, Form.eval_dbar_ofFun hy' hy, Ext.eval_ι, hu.ofFun_value]
  rw [ddbar, hd, Form.eval_smul, Form.eval_d _ ht, flat_apply, map_smul, smul_eq_mul,
    Ext.eval_d ((Form.dbar u).smoothAt_eval ht).differentiableAt, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
    (he _).fderiv_eq, ← sub_eq_add_neg]
  rfl

/-- A holomorphic change of determinant frame adds only a harmonic term. -/
theorem levi_change {f g : ℂ → ℝ} {l : ℂ → ℂ} {a : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), f t = g t + (l t).re) (hl : AnalyticAt ℂ l 0)
    (hg : Tendsto (leviQuotient g) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (leviQuotient f) (𝓝[≠] 0) (𝓝 a) := by
  have ha := hg.add (leviQuotient_re hl)
  rw [add_zero] at ha
  refine ha.congr' ?_
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi := ht.const_mul Complex.I
  rw [mul_zero] at hi
  have hm := ht.neg
  have hn := hi.neg
  rw [neg_zero] at hm hn
  filter_upwards [ht.eventually h, hm.eventually h, hi.eventually h, hn.eventually h]
    with t h₁ h₂ h₃ h₄
  simp only [leviQuotient, h₁, h₂, h₃, h₄, h.self_of_nhds]
  ring

/-- Convert a scalar weight limit into the chart evaluation of the global
curvature, using only the defining local representatives of the metric. -/
theorem eval_of_weight_limit {L : Frames Y} {φ : Y → ℝ} (hm : L.Represents φ η)
    (hz : z ∈ e.target) {f : Y → ℂ} (hf : L.frame f (e.symm z)) (v : Cn n) {b : ℝ}
    (hl : Tendsto (leviQuotient (fun t : ℂ ↦ φ (e.symm (z + t • v)) -
      Real.log (‖f (e.symm (z + t • v))‖ ^ 2))) (𝓝[≠] 0) (𝓝 b)) :
    flat (η.eval e.symm z) v v = (↑(b / Real.pi) : ℂ) := by
  obtain ⟨U,u,hx,hu,he,hd⟩ := hm _ _ hf
  have ht : Tests U e.symm z := ⟨(e.symm_regAt hz).smoothAt,hx⟩
  let g := fun y ↦ φ (e.symm y) - Real.log (‖f (e.symm y)‖ ^ 2)
  have eq : u.value ∘ e.symm =ᶠ[𝓝 z] fun y ↦ (g y : ℂ) := by
    filter_upwards [ht.eventually] with y hy using he _ hy.mem
  have hs : ContDiffAt ℝ ∞ (u.value ∘ e.symm) z :=
    ((u.smoothOn_value hx).comp ht.smoothAt).contDiffAt
  have hg : ContDiffAt ℝ 2 g z := by
    apply ((Complex.reCLM.contDiff.contDiffAt.comp z hs).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).congr_of_eventuallyEq
    filter_upwards [eq] with y hy
    simp only [Function.comp_apply, Complex.reCLM_apply] at *
    rw [hy, Complex.ofReal_re]
  rw [← Form.eval_restr (β := η) (le := le_top) ht, ← hd, eval_ddbar hu hz hx,
    chernEval_congr eq]
  exact chernEval_of_levi_limit hg v hl
end Curvature

section Normalization
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {F : ℂ → Flag M} {p : ℤ} {r : ℕ} {u : Fin r → ℂ → V}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ

private lemma det_hol {A : ℂ → Mat} (h : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0) :
    AnalyticAt ℂ (fun z ↦ (A z).det) 0 := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ h (σ i) i)

private lemma inv_hol {A : ℂ → Mat} (h : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0)
    (h₀ : A 0 = 1) (i j : Fin r) : AnalyticAt ℂ (fun z ↦ (A z)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((det_hol h).inv (by simp [h₀])).mul
  apply det_hol (A := fun z ↦ (A z).updateRow j (Pi.single i 1))
  intro k l
  by_cases he : k = j
  · simp only [he, Matrix.updateRow_self]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_apply, he, ite_false] using h k l

def mix (u : Fin r → ℂ → V) (A : ℂ → Mat) (j : Fin r) (z : ℂ) : V :=
  ∑ i, A z i j • u i z

private lemma gram_mix (F : ℂ → Flag M) (p : ℤ) (u : Fin r → ℂ → V) (A : ℂ → Mat) (z : ℂ) :
    gram F p (mix u A) z = ((A z).conjTranspose * gram F p u z) * A z := by
  ext i j
  simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    mix, map_sum, map_smul, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, starRingEnd_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mix_lift (a : ∀ i, Lift F p (u i)) {A : ℂ → Mat}
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0) (j : Fin r) :
    Lift F p (mix u A j) := by
  refine ⟨⟨Finset.analyticAt_fun_sum _ (fun i _ ↦ (hA i j).smul (a i).sec.hol), ?_⟩, ?_⟩
  · filter_upwards [eventually_all.mpr (fun i ↦ (a i).sec.mem)] with z hz
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hz i)
  · filter_upwards [eventually_all.mpr (fun i ↦ (a i).gauge)] with z hz
    simp only [mix, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

private lemma lift_q (a : ∀ i, Lift F p (u i)) (i : Fin r) :
    (F 0).Q p (u i 0) = u i 0 := by
  rw [Flag.Q, sub_apply, (F 0).P_eq (a i).sec.mem.self_of_nhds, (a i).gauge.self_of_nhds, sub_zero]

/-- Invert the holomorphic central coordinate matrix. No derivative or
normalization of the section away from the centre needs to be specified. -/
theorem normalize (a : ∀ i, Lift F p (u i)) (h₀ : gram F p u 0 = 1) :
    ∃ A : ℂ → Mat, A 0 = 1 ∧ (∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0) ∧
      (∀ i, mix u A i 0 = u i 0) ∧ NormalFrame F p (mix u A) := by
  let B (z : ℂ) : Mat := Matrix.of fun i j ↦ (sg p : ℂ) * M.h (u i 0) (u j z)
  have hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) 0 := by
    intro i j
    exact analyticAt_const.mul (((M.h (u i 0)).toContinuousLinearMap.analyticAt _).comp (a j).sec.hol)
  have h₀' : B 0 = 1 := by simpa only [gram, lift_q a, B] using h₀
  let A := fun z ↦ (B z)⁻¹
  have hA : A 0 = 1 := by simp [A, h₀']
  have h : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0 := inv_hol hB h₀'
  have hm (i : Fin r) : mix u A i 0 = u i 0 := by simp [mix,hA,Matrix.one_apply]
  refine ⟨A,hA,h,hm,mix_lift a h,?_,?_⟩
  · intro i j
    rw [hm, hm]
    exact congrArg (fun C : Mat ↦ C i j) h₀'
  intro i j
  have hn := (det_hol hB).continuousAt.eventually_ne (by simp [h₀'] : (B 0).det ≠ 0)
  filter_upwards [hn] with z hz
  rw [hm, hm]
  apply mul_left_cancel₀ (show (sg p : ℂ) ≠ 0 by exact Complex.ofReal_ne_zero.mpr (zpow_ne_zero p (by norm_num : (-1 : ℝ) ≠ 0)))
  have he := congrArg (fun C : Mat ↦ C i j)
    ((Matrix.mul_nonsing_inv (B z) (isUnit_iff_ne_zero.mpr hz)).trans h₀'.symm)
  simp only [B, Matrix.mul_apply, Matrix.of_apply] at he
  simpa only [mix, A, B, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc,
    mul_comm, mul_left_comm] using he

open scoped MatrixOrder ComplexOrder in
private lemma unit_change (F : ℂ → Flag M) (p : ℤ) (u : Fin r → ℂ → V)
    (hd : (gram F p u 0).det ≠ 0) :
    ∃ A : Mat, A.det ≠ 0 ∧ gram F p (mix u (fun _ ↦ A)) 0 = 1 := by
  have hp : 0 ≤ gram F p u 0 := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp only [Matrix.conjTranspose_apply, gram, Matrix.of_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal, M.symm.eq]
    intro x
    let w := ∑ i, x i • (F 0).Q p (u i 0)
    have he : star x ⬝ᵥ (gram F p u 0).mulVec x = (sg p : ℂ) * M.h w w := by
      simp only [w, dotProduct, Matrix.mulVec, gram, Matrix.of_apply, Pi.star_apply,
        map_sum, map_smul, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, starRingEnd_apply, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [he, Complex.nonneg_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have hw : w ∈ (F 0).grade p := Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ ((F 0).Q_mem p _)
    have hz := congrArg Complex.im (M.symm.eq w w)
    rw [Complex.conj_im] at hz
    exact ⟨(F 0).grade_nonneg hw, by rw [show (M.h w w).im = 0 by linarith, mul_zero]⟩
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  rw [Matrix.star_eq_conjTranspose] at hB
  rw [hB, Matrix.det_mul] at hd
  have h₁ := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hd).1
  have h₂ := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hd).2
  exact ⟨B⁻¹,by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero h₂.ne_zero,
    by rw [gram_mix, hB, Matrix.conjTranspose_nonsing_inv, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ h₁, Matrix.one_mul, Matrix.mul_nonsing_inv _ h₂]⟩

private lemma gram_cont (h : Horizontal (fun z ↦ (F z).fil) 0) (a : ∀ i, Lift F p (u i)) :
    ContinuousAt (fun z ↦ (gram F p u z).det) 0 := by
  have he (i : Fin r) : ContinuousAt (fun z ↦ (F z).Q p (u i z)) 0 :=
    ((Flag.continuous_Q p).continuousAt.comp h.continuousAt).clm_apply (a i).sec.hol.continuousAt
  have hh : Continuous (fun t : V × V ↦ M.h t.1 t.2) := M.continuous_h continuous_fst continuous_snd
  have hc : ContinuousAt (gram F p u) 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact continuousAt_const.mul (hh.continuousAt.comp ((he i).prodMk (he j)))
  exact (continuous_id (X := Mat)).matrix_det.continuousAt.comp hc

private lemma levi_mix {A : ℂ → Mat} (h : Horizontal (fun z ↦ (F z).fil) 0)
    (a : ∀ i, Lift F p (u i)) (hd : (gram F p u 0).det ≠ 0)
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0) (ha : (A 0).det ≠ 0) {b : ℝ}
    (hl : Tendsto (leviQuotient (fun t ↦ Real.log ‖(gram F p (mix u A) t).det‖)) (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (leviQuotient (fun t ↦ Real.log ‖(gram F p u t).det‖)) (𝓝[≠] 0) (𝓝 b) := by
  let d := fun t ↦ (A t).det
  have hd' : AnalyticAt ℂ d 0 := det_hol hA
  have hl' : AnalyticAt ℂ (fun t ↦ Complex.log (d t / d 0)) 0 :=
    (hd'.div analyticAt_const ha).clog (by simp only [Pi.div_apply,d,div_self ha]; exact Complex.one_mem_slitPlane)
  let l := fun t ↦ (-2 : ℂ) * (Complex.log (d t / d 0) + Complex.log (d 0))
  refine levi_change (l := l) ?_ (analyticAt_const.mul (hl'.add analyticAt_const)) hl
  filter_upwards [(gram_cont h a).eventually_ne hd, hd'.continuousAt.eventually_ne ha] with t ht ht'
  have hd₀ : ‖d 0‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hdt := norm_ne_zero_iff.mpr ht'
  have hgt := norm_ne_zero_iff.mpr ht
  rw [gram_mix, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul,
    norm_mul, norm_star]
  change _ = Real.log (‖d t‖ * ‖(gram F p u t).det‖ * ‖d t‖) + _
  simp only [l, Complex.neg_re, Complex.mul_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.add_re, Complex.log_re, norm_div, Real.log_div hdt hd₀,
    Real.log_mul (mul_ne_zero hdt hgt) hdt, Real.log_mul hdt hgt, neg_zero, zero_mul]
  ring

private lemma levi_lift (h : Horizontal (fun z ↦ (F z).fil) 0) (a : ∀ i, Lift F p (u i))
    (hd : (gram F p u 0).det ≠ 0) (hk : ∀ i, lowering F 0 1 (u i 0) = 0) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (leviQuotient (fun t ↦ Real.log ‖(gram F p u t).det‖))
      (𝓝[≠] 0) (𝓝 b) := by
  obtain ⟨B,hB,h₀⟩ := unit_change F p u hd
  let v := mix u (fun _ ↦ B)
  have hB' : ∀ i j, AnalyticAt ℂ (fun _ : ℂ ↦ B i j) 0 := fun _ _ ↦ analyticAt_const
  have av : ∀ i, Lift F p (v i) := mix_lift a (A := fun _ ↦ B) hB'
  obtain ⟨A,ha,hA,he,am⟩ := normalize av h₀
  have hm (i : Fin r) : lowering F 0 1 (mix v A i 0) = 0 := by
    rw [he]
    simp only [v, mix, map_sum, map_smul, hk, smul_zero, Finset.sum_const_zero]
  obtain ⟨b,hb,hl⟩ := gram_levi_nonneg h am hm
  exact ⟨b,hb,levi_mix (A := fun _ ↦ B) h a hd hB' hB
    (levi_mix h av (by simp [v,h₀]) hA (by simp [ha]) hl)⟩

/-- Arbitrary holomorphic representatives in the filtration are allowed.
Only their quotient values at zero must be independent and killed by the
Higgs differential. In particular there is no adapted-frame hypothesis. -/
theorem levi_of_sections (h : Horizontal (fun z ↦ (F z).fil) 0)
    (a : ∀ i, IsSection (fun z ↦ (F z).fil) 0 p (u i))
    (hd : (gram F p u 0).det ≠ 0)
    (hk : ∀ i, lowering F 0 1 ((F 0).Q p (u i 0)) = 0) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (leviQuotient (fun t ↦ Real.log ‖(gram F p u t).det‖))
      (𝓝[≠] 0) (𝓝 b) := by
  choose v av hv using fun i ↦ exists_lift h (a i)
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), gram F p u z = gram F p v z := by
    filter_upwards [eventually_all.mpr hv] with z hz
    ext i j
    simp only [gram, Matrix.of_apply, hz]
  have hvk (i : Fin r) : lowering F 0 1 (v i 0) = 0 := by
    rw [← lift_q av i, (hv i).self_of_nhds, hk]
  obtain ⟨b,hb,hl⟩ := levi_lift h av (by rwa [← he.self_of_nhds]) hvk
  refine ⟨b,hb,levi_change (l := fun _ ↦ 0) ?_ analyticAt_const hl⟩
  filter_upwards [he] with z hz
  simp [hz]
end Normalization

section Comparison
open Kahler
variable {X : Scheme.{0}} {E N : ModSh.{0,0,0} X.𝒪}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {θ : E.Hom N} {S : E.Sub} {r : ℕ} {x : X.pt ℂ}

/-- Geometric comparison along one disc. `read` evaluates the graded piece,
`contract` evaluates the target and contracts against the direction. Both
are semilinear for evaluation at the *same* complex point. Only the values
of the projected columns at the centre are tested for membership. The last
equality allows a change of local frame and positive powers of the metric. -/
def Disc (M : Model V) (θ : E.Hom N) (S : E.Sub) (r : ℕ) (x : X.pt ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∃ (F : ℂ → Flag M) (p : ℤ) (u : Fin r → ℂ → V)
    (read : E x.support →ₛₗ[x.evalOs] V) (contract : N x.support →ₛₗ[x.evalOs] V),
    Horizontal (fun z ↦ (F z).fil) 0 ∧
    (∀ i, IsSection (fun z ↦ (F z).fil) 0 p (u i)) ∧ (gram F p u 0).det ≠ 0 ∧
    (∀ w, lowering F 0 1 (read w) = contract (θ x.support w)) ∧
    (∀ i, (F 0).Q p (u i 0) ∈ Submodule.span ℂ
      (Set.range fun w : S.stalk x.support ↦ read w.val)) ∧
    ∃ (c : ℝ) (l : ℂ → ℂ), 0 < c ∧ AnalyticAt ℂ l 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ψ t = c * Real.log ‖(gram F p u t).det‖ + (l t).re

/-- The sheaf kernel condition is what kills the lower-grade term.
No curvature assertion is included in `Disc`. -/
theorem Disc.levi {ψ : ℂ → ℝ} (d : Disc M θ S r x ψ) (hk : S ≤ θ.ker) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (leviQuotient ψ) (𝓝[≠] 0) (𝓝 b) := by
  obtain ⟨F,p,u,read,contract,h,a,hd,he,hs,c,l,hc,hl,hψ⟩ := d
  have hsub : Submodule.span ℂ (Set.range fun w : S.stalk x.support ↦ read w.val) ≤
      LinearMap.ker (lowering F 0 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have hw : θ x.support w.val = 0 := ModSh.Sub.le_def.mp hk x.support w.property
    change lowering F 0 1 (read w.val) = 0
    rw [he, hw, map_zero]
  obtain ⟨b,hb,hlim⟩ := levi_of_sections h a hd (fun i ↦ hsub (hs i))
  refine ⟨c*b,mul_nonneg hc.le hb,levi_change hψ hl ?_⟩
  exact (hlim.const_mul c).congr fun t ↦ by unfold leviQuotient; ring

variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] {L : Frames Y}
    {ρ : Y → X.pt ℂ} {φ : Y → ℝ} {Ω : Set Y} {η : Form Y}

/-- Compare the local weights of a given line to moving quotient norms only
on `Ω`. No chart or direction over its complement enters the comparison. -/
def OnDiscs (M : Model V) (θ : E.Hom N) (S : E.Sub) (r : ℕ) (ρ : Y → X.pt ℂ)
    (L : Frames Y) (φ : Y → ℝ) (Ω : Set Y) : Prop :=
  ∀ ⦃n : ℕ⦄ (e : Analytic.Chart Y (Cn n)) (z : Cn n), z ∈ e.target → e.symm z ∈ Ω →
    ∀ v : Cn n, v ≠ 0 → ∃ f, L.frame f (e.symm z) ∧
      Disc M θ S r (ρ (e.symm z)) (fun t ↦ φ (e.symm (z + t • v)) -
        Real.log (‖f (e.symm (z + t • v))‖ ^ 2))

/-- Only the smooth metric extends across the bad locus. We do not extend
an orthonormal frame, or even assume that `S` is locally free there. -/
theorem semipositive_of_dense (hk : S ≤ θ.ker) (hm : L.Represents φ η)
    (hΩ : Dense Ω) (h : OnDiscs M θ S r ρ L φ Ω) : SmoothMetric.Semipositive η := by
  intro n e z hz v hv
  have ht : Tests ⊤ e.symm z := ⟨(e.symm_regAt hz).smoothAt,trivial⟩
  have hc : ContinuousAt (fun y ↦ (flat (η.eval e.symm y) v v).re) z := by
    simp only [flat_apply]
    exact Complex.continuous_re.continuousAt.comp
      ((Ext.eval ![v,J v]).continuous_of_finiteDimensional.continuousAt.comp
        (η.smoothAt_eval ht).continuousAt)
  have hf : ∃ᶠ y in 𝓝 z, e.symm y ∈ Ω := by
    have he : Filter.map e.symm (𝓝 z) = 𝓝 (e.symm z) := e.symm.map_nhds_eq hz
    have hd := mem_closure_iff_frequently.mp (hΩ (e.symm z))
    rwa [← he, frequently_map] at hd
  apply ge_of_tendsto_of_frequently hc.tendsto
  refine (hf.and_eventually (e.open_target.eventually_mem hz)).mono ?_
  rintro y ⟨hy,hy'⟩
  obtain ⟨f,hf,hd⟩ := h e y hy' hy v hv
  obtain ⟨b,hb,hl⟩ := hd.levi hk
  rw [eval_of_weight_limit hm hy' hf v hl, Complex.ofReal_re]
  exact div_nonneg hb Real.pi_pos.le

/-- The analytic-to-algebraic step uses Kodaira and GAGA; the sign is
proved above, not taken as an assumption on the global form. -/
theorem approximable_of_dense {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
    {A : Z.X.Line} {ρ : Z.pt cxPt → X.pt ℂ} {φ : Z.pt cxPt → ℝ}
    {Ω : Set (Z.pt cxPt)} {η : Form (Z.pt cxPt)}
    (hk : S ≤ θ.ker) (hm : (frames (Z.holLine cxPt A)).Represents φ η)
    (hΩ : Dense Ω) (h : OnDiscs M θ S r ρ (frames (Z.holLine cxPt A)) φ Ω) :
    Approximable A :=
  SmoothMetric.approximable_of_semipositive Z cxPt ⟨φ,hm⟩ (semipositive_of_dense hk hm hΩ h)
end Comparison

#print axioms exists_lift
#print axioms gram_levi_nonneg
#print axioms eval_ddbar
#print axioms eval_of_weight_limit
#print axioms normalize
#print axioms levi_of_sections
#print axioms Disc.levi
#print axioms semipositive_of_dense
#print axioms approximable_of_dense
end Positive.Active.Deng.SatPositive

/-! ## Application to the actual last image of the fixed starting map -/
open Set CategoryTheory.Limits Bridge434.Cech
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction.Twisted
open Deng Deng.TorsionDet Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {Λ : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H Λ f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

variable (T : r.Twisted W D l) {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "R₁" => T.lastRank C i hi hlen hb

local notation "L₁" => T.lastDet C i hi hlen hb
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C) i hi
local notation "θ₁" => Chain.θ (Chain.ofGrading C) k₁
open SatPositive
local notation "D₁" => T.lastSatDet C i hi hlen hb
local notation "j₁" => T.lastInclusion C i hi hlen hb
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "Y₁" => T.B.Z.pt cxPt
local notation "F₁" => frames (T.B.Z.holLine cxPt D₁⁻¹)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {P₁ : Model V}

/-- The terminal order and the ambient saturation are those of the given
morphism `i`. The column differential is not assumed zero. -/
theorem lastSat_levi {x : T.B.Z.X.pt ℂ} {ψ : ℂ → ℝ}
    (d : Disc P₁ θ₁ S₁ R₁ x ψ) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (Higgs.Plucker.leviQuotient ψ) (𝓝[≠] 0) (𝓝 b) :=
  d.levi (T.lastSaturation_le_ker C i hi hlen hb)

/-- The line of the saturated image: no symmetric-power generation test. -/
theorem lastSatDet_inv_of_discs {φ : T.B.Z.pt cxPt → ℝ} {Ω : Set (T.B.Z.pt cxPt)}
    {η : Form (T.B.Z.pt cxPt)} (hm : (F₁).Represents φ η) (hΩ : Dense Ω)
    (h : OnDiscs P₁ θ₁ S₁ R₁ (fun x : Y₁ ↦ x.val) F₁ φ Ω) :
    Approximable D₁⁻¹ :=
  approximable_of_dense (T.lastSaturation_le_ker C i hi hlen hb) hm hΩ h

/-- The *original* image need not be saturated in codimension one. -/
theorem lastDet_inv_of_discs {φ : T.B.Z.pt cxPt → ℝ} {Ω : Set (T.B.Z.pt cxPt)}
    {η : Form (T.B.Z.pt cxPt)} (hm : (F₁).Represents φ η) (hΩ : Dense Ω)
    (h : OnDiscs P₁ θ₁ S₁ R₁ (fun x : Y₁ ↦ x.val) F₁ φ Ω) :
    Approximable L₁⁻¹ := by
  simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul] using
    (T.lastSatDet_inv_of_discs C i hi hlen hb hm hΩ h).mul_eff
      (T.lastSatDet_div_lastDet C i hi hlen hb)

theorem big_of_last_discs {φ : T.B.Z.pt cxPt → ℝ} {Ω : Set (T.B.Z.pt cxPt)}
    {η : Form (T.B.Z.pt cxPt)} (hm : (F₁).Represents φ η) (hΩ : Dense Ω)
    (h : OnDiscs P₁ θ₁ S₁ R₁ (fun x : Y₁ ↦ x.val) F₁ φ Ω) :
    Big (canonical T.B.Z.π) :=
  T.big_of_det_dual C i hi hlen hb (T.lastDet_inv_of_discs C i hi hlen hb hm hΩ h)

/-- A metric downstairs is unnecessary if the determinant has a smooth
metric after removing an effective Cartier divisor upstairs. The comparison
still reads the *original* stalks and the original terminal Higgs arrow. -/
theorem lastDet_inv_of_modified_discs {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π]
    [IsIntegral Z.X] (g : Z ⟶ T.B.Z) (hg : Birat g.hom)
    {J : Z.X.IdealSheafData} (hJ : J.IsCartier) {φ' : Z.pt cxPt → ℝ}
    {η' : Form (Z.pt cxPt)} {Ω' : Set (Z.pt cxPt)}
    (hm : (frames (Z.holLine cxPt (g.hom.lineMap D₁⁻¹ / cartierLine J))).Represents φ' η')
    (hΩ : Dense Ω') (h : OnDiscs P₁ θ₁ S₁ R₁ (fun z : Z.pt cxPt ↦ (g.pt z).val)
      (frames (Z.holLine cxPt (g.hom.lineMap D₁⁻¹ / cartierLine J))) φ' Ω') :
    Approximable L₁⁻¹ := by
  have hp := approximable_of_dense (T.lastSaturation_le_ker C i hi hlen hb) hm hΩ h
  have hd := hp.mul_eff (SmoothMetric.eff_cartier hJ)
  rw [div_mul_cancel] at hd
  have : IsProper (g.hom ≫ T.B.Z.π) := by rw [g.over]; exact IsProjective.isProper Z.π
  have := IsProper.of_comp g.hom T.B.Z.π
  have hs := SmoothMetric.approximable_of_pull T.B.Z hg hd
  simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul] using
    hs.mul_eff (T.lastSatDet_div_lastDet C i hi hlen hb)

#print axioms lastSat_levi
#print axioms lastSatDet_inv_of_discs
#print axioms lastDet_inv_of_discs
#print axioms big_of_last_discs
#print axioms lastDet_inv_of_modified_discs
end Positive.Active.SelectedFrame.Restriction.Twisted
end
