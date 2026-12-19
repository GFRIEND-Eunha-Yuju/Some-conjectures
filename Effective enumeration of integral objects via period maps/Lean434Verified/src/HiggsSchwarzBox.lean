import HiggsSchwarzBlock
import HiggsGeneralSNC

/-! # Horizontal logarithmic derivatives are uniformly bounded

Lift to the entire logarithmic cover. A fixed smaller polydisc admits one
positive radius on every line of norm at most one, even at arbitrary winding
and arbitrary relative rates of approach to intersections of the boundary.
The estimate uses the Hodge norm at the point in question on *both* sides.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Higgs.Plucker
open PathGeneration HodgeAdapter Q478.Twelve.CentralPolarization
  Q478.Twelve.PolarizedDifferential Q478.Twelve.PolarizedCurvature PolyDisc
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V} {F : E → Flag M} {x : E}

/-- Chain rule on a single block; no coordinate trivialization of the quotient
is needed. -/
theorem lowering_line (hf : HAt F x) (w : E) (p : ℤ) (v : V) :
    lowering (fun t : ℂ => F (x + t • w)) 0 1 ((F x).Q p v) = lowering F x w ((F x).Q p v) := by
  let g : ℂ → E := fun t => x + t • w
  have h0 : g 0 = x := by simp [g]
  have hg : HasDerivAt g w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add x)
  have ht : HAt (F ∘ g) 0 := hf.lineAt w
  have he := congrArg (fun a : Module.End ℂ V => a v) (graph_derivative_block ht p 1)
  have he' := congrArg (fun a : Module.End ℂ V => a v) (graph_derivative_block hf p w)
  change fderiv ℂ (fun t => (F (g 0)).graph (F (g t)) p) 0 1 v =
    lowering (F ∘ g) 0 1 ((F (g 0)).Q p v) at he
  rw [h0] at he
  let f := fun y => (F x).graph (F y) p
  have hd : DifferentiableAt ℂ f (g 0) := by
    rw [h0]; exact (hf.analyticAt_graph (F x).mem_hood p).differentiableAt
  have hd' : fderiv ℂ (f ∘ g) 0 1 = fderiv ℂ f x w := by
    rw [fderiv_comp _ hd hg.differentiableAt,ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv, hg.deriv, h0]
  exact he.symm.trans ((congrArg (fun a => a v) hd').trans he')

variable {s ρ : ℝ} {n : ℕ}

theorem logSubbox_tube (hs : 0 < s) (hsρ : s < ρ) :
    ∃ R : ℝ, 0 < R ∧ ∀ {d : ℕ} (A : Finset (Fin d)), ∀ z ∈ logSubbox A s,
      ∀ u : Cn d, ‖u‖ ≤ R → z + u ∈ logBox A ρ := by
  let R := min ((ρ-s)/2) ((Real.log ρ-Real.log s)/2)
  have hl := Real.log_lt_log hs hsρ
  refine ⟨R, lt_min (by linarith) (by linarith), ?_⟩
  intro d A z hz u hu i
  have ha := hz i
  have hb := (norm_le_pi_norm u i).trans hu
  by_cases hi : i ∈ A
  · simp only [ite_eq_left hi] at ha
    simp only [logDomain,ite_eq_left hi,Set.mem_ofPred_eq,Pi.add_apply,Complex.add_re]
    have hc := (abs_le.mp ((Complex.abs_re_le_norm (u i)).trans (hb.trans (min_le_right _ _)))).1
    linarith
  · simp only [ite_eq_right hi] at ha
    simp only [logDomain,ite_eq_right hi,mem_ball,dist_zero_right,Pi.add_apply]
    refine (norm_add_le _ _).trans_lt ?_
    linarith [hb.trans (min_le_left _ _)]

/-- The constant is independent of the dimension, the set of branches, the
point, the lift of the point, the horizontal marking and the input vector. -/
theorem uniform_lowering_logBox (M : Model V) (p : ℤ) (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ} (A : Finset (Fin d)) (F : Cn d → Flag M),
      (∀ z ∈ logBox A ρ, HAt F z) → ∀ z ∈ logSubbox A s, ∀ w : Cn d, ‖w‖ ≤ 1 → ∀ v,
      hodgeNorm (F z) (lowering F z w ((F z).Q p v)) ≤ K * hodgeNorm (F z) v := by
  obtain ⟨C,hC,h⟩ := uniform_lowering_disc M p
  obtain ⟨R,hR,hr⟩ := logSubbox_tube hs hsρ
  refine ⟨C/R,div_pos hC hR,?_⟩
  intro d A F hf z hz w hw v
  have ha (t : ℂ) (ht : ‖t‖ ≤ 1) : z + t • ((R : ℂ) • w) ∈ logBox A ρ := by
    apply hr A z hz
    rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    simpa only [one_mul,mul_one] using mul_le_mul ht
      (mul_le_mul_of_nonneg_left hw hR.le) (mul_nonneg hR.le (norm_nonneg _)) zero_le_one
  have hd (t : ℂ) (ht : ‖t‖ ≤ 1) : HAt (fun b : ℂ => F (z + b • ((R : ℂ) • w))) t :=
    line_hAt (hf _ (ha t ht)).lineAt
  have hb := h _ hd v
  simp only [zero_smul,add_zero] at hb
  rw [lowering_line (hf z (logSubbox_subset hs hsρ hz)), map_smul, LinearMap.smul_apply,
    GeneralSNC.hodgeNorm_complex,Complex.norm_real,Real.norm_of_nonneg hR.le] at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hR,mul_comm _ R]
  exact hb

#print axioms lowering_line
#print axioms logSubbox_tube
#print axioms uniform_lowering_logBox
end Positive.Active.Higgs.Plucker
end
