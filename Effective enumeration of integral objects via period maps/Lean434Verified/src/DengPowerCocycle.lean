import DengMetricCocycle

/-! # Local scalar gauges for tensor powers of an analytic line

In a punctured chart, scalar functions are given relative to the marked
frames. They are not presumed to be restrictions of functions in the
ambient chart. All powers are taken *before* extension; we do not identify
the prolongation of a tensor power with the power of a prolongation.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
universe u
namespace HolCocycle
variable {I : Type u}
section Power
variable {X : Type} [TopologicalSpace X] [Plots X] (C : HolCocycle X I)

/-- Assemble an actual local frame of the power on an open, using only
punctured coefficient functions and their transformation rule there. -/
theorem power_frame (n : ℕ) {V : Set X} (ho : IsOpen V) (c : I → X → ℂ)
    (hc : ∀ i p, p ∈ V → p ∈ C.domain i → HolAt (c i) p ∧ c i p ≠ 0)
    (he : ∀ i j p, p ∈ V → p ∈ C.domain i → p ∈ C.domain j →
      c i p * C.factor i j p ^ n = c j p) :
    ∃ u : (HolSheaf X).Rawˣ, (∀ p ∈ V, (C.line ^ n).RegAt p u) ∧
      ∀ i p, p ∈ V → p ∈ C.domain i → vals u.val p = c i p * vals (C.frame i).val p ^ n := by
  let s (i : I) : (HolSheaf X).Raw := HolSheaf.germ (c i) * (C.frame i).val ^ n
  have hr (i : I) (p : X) (hp : p ∈ V) (hi : p ∈ C.domain i) : (C.line ^ n).RegAt p (s i) :=
    ((C.regular hi).pow n).left_mul (HolSheaf.regAt_germ (hc i p hp hi).1)
  have hv (i : I) (p : X) (hp : p ∈ V) (hi : p ∈ C.domain i) :
      vals (s i) p = c i p * vals (C.frame i).val p ^ n := by
    unfold s
    rw [map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]
    exact congrArg (fun z => z * _) (value_holGerm (hc i p hp hi).1)
  have ht (i j : I) (p : X) (hp : p ∈ V) (hi : p ∈ C.domain i) (hj : p ∈ C.domain j) :
      s i p = s j p := by
    apply unique_vals (hr i p hp hi) (hr j p hp hj)
    filter_upwards [ho.eventually_mem hp,(C.opened i).eventually_mem hi,
      (C.opened j).eventually_mem hj] with q hq hiq hjq
    rw [hv i q hq hiq,hv j q hq hjq,C.transition hiq hjq,mul_pow,← mul_assoc,he i j q hq hiq hjq]
  let t : (HolSheaf X).Raw := fun p => s (C.anchor p) p
  have ht' (i : I) (p : X) (hp : p ∈ V) (hi : p ∈ C.domain i) :
      (LineBundle.unitize t).val p = s i p := by
    have h : t p = s i p := ht _ _ p hp (C.mem_anchor p) hi
    have hu : IsUnit (t p) := by
      rw [h,← vals_isUnit,hv i p hp hi]
      exact mul_ne_zero (hc i p hp hi).2 (pow_ne_zero _ (vals_ne _ _))
    exact (LineBundle.unitize_apply hu).trans h
  refine ⟨LineBundle.unitize t,fun p hp => ?_,fun i p hp hi => ?_⟩
  · apply (hr _ p hp (C.mem_anchor p)).congr
    filter_upwards [ho.eventually_mem hp,(C.opened _).eventually_mem (C.mem_anchor p)] with q hq hi
    exact (ht' _ q hq hi).symm
  · exact (congrArg (fun z : HolOs p => HolRing.value z) (ht' i p hp hi)).trans (hv i p hp hi)

end Power
open MetricCocycle
variable {Y : SchFT ℂ} {D : Set Y.X} (C : HolCocycle (Off D) I)
    (m : I → Off D → ℝ) (n : ℕ)

/-- At each boundary point one punctured scalar gauge suffices. Its length
is measured in the original local metric and no identifications between
neighbourhoods of different boundary points are required. -/
def HasPowerGauge : Prop :=
  ∀ y : Y.ratPt, y.val.support ∈ D →
    ∃ (V : Set Y.ratPt) (c : I → Off D → ℂ) (l : Off D → ℝ), IsOpen V ∧ y ∈ V ∧
      (∀ i p, p.val ∈ V → p ∈ C.domain i → HolAt (c i) p ∧ c i p ≠ 0 ∧
        l p = ‖c i p‖ * (Real.sqrt (m i p)) ^ n) ∧
      (∀ i j p, p.val ∈ V → p ∈ C.domain i → p ∈ C.domain j →
        c i p * C.factor i j p ^ n = c j p) ∧ Adapted D V l

/-- The same auxiliary metric is used in all degrees. -/
theorem power_frames {w : Off D → ℝ}
    (hm : ∀ i p, p ∈ C.domain i → m i p = ‖vals (C.frame i).val p‖ ^ 2 * w p)
    (h : C.HasPowerGauge m n) :
    HasFrames D (C.line ^ n) ((fun p => Real.sqrt (w p)) ^ n) := by
  intro y hy
  obtain ⟨V,c,l,hV,hyV,hc,he,ha⟩ := h y hy
  obtain ⟨u,hr,hu⟩ := C.power_frame n (hV.preimage continuous_subtype_val) c
    (fun i p hv hi => ⟨(hc i p hv hi).1,(hc i p hv hi).2.1⟩) he
  refine ⟨V,u,hV,hyV,hr,?_⟩
  intro z hz hd a
  have hl : length (fun p => (Real.sqrt (w p)) ^ n) u =ᶠ[punct D z] l := by
    filter_upwards [punct_mem D (hV.mem_nhds hz)] with p hv
    have hi := C.mem_anchor p
    rw [length,hu _ p hv hi,(hc _ p hv hi).2.2,hm _ p hi,norm_mul,norm_pow,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_pow,mul_assoc]
  obtain ⟨hs,α,B,hα,hB,hb⟩ := ha z hz hd a
  refine ⟨(Slow.off_germ_iff a hl).mpr hs,α,B,hα,hB,?_⟩
  filter_upwards [hl,hb] with p hp hb' using hp.symm ▸ hb'

/-- Gauge conditions do not depend on the auxiliary discontinuous frame. -/
theorem algebraic_power [Smooth Y.π] [IsProjective Y.π] (hD : SNC Y.π D)
    (hp : ∀ i p, p ∈ C.domain i → 0 < m i p)
    (hg : ∀ i j p, p ∈ C.domain i → p ∈ C.domain j →
      m i p = ‖C.factor i j p‖ ^ 2 * m j p) (h : C.HasPowerGauge m n) :
    ∃ M : Y.X.Line, (restrictLine D (Y.holLine cxPt M)).Isomorphic (C.line ^ n) := by
  obtain ⟨w,hw,hm⟩ := C.glue_metric m hp hg
  exact MetricCocycle.algebraize hD _ (fun p => pow_pos (Real.sqrt_pos.mpr (hw p)) n)
    (C.power_frames m n hm h)

/-- Algebraize all prolongations together and retain their local markings. -/
theorem power_family [Smooth Y.π] [IsProjective Y.π] (hD : SNC Y.π D)
    (hp : ∀ i p, p ∈ C.domain i → 0 < m i p)
    (hg : ∀ i j p, p ∈ C.domain i → p ∈ C.domain j →
      m i p = ‖C.factor i j p‖ ^ 2 * m j p) (h : ∀ n : ℕ, C.HasPowerGauge m n) :
    ∃ (w : Off D → ℝ) (M : ℕ → Y.X.Line), (∀ p, 0 < w p) ∧
      (∀ i p, p ∈ C.domain i → m i p = (length w (C.frame i) p) ^ 2) ∧
      ∀ n : ℕ, Prolongs D (C.line ^ n) (w ^ n) (M n) := by
  obtain ⟨w,hw,hm⟩ := C.glue_metric m hp hg
  let v := fun p => Real.sqrt (w p)
  have hv (p) : 0 < v p := Real.sqrt_pos.mpr (hw p)
  choose M hM using fun n => MetricCocycle.prolong hD _ (w := v ^ n)
    (fun p => pow_pos (hv p) n) (C.power_frames m n hm (h n))
  refine ⟨v,M,hv,?_,hM⟩
  intro i p hi
  rw [hm i p hi,length,mul_pow,show (v p) ^ 2 = w p from Real.sq_sqrt (hw p).le]

#print axioms power_frames
#print axioms power_family
#print axioms power_frame
#print axioms algebraic_power
end HolCocycle
end Positive.Active.Deng
end
