import Base405
open Real Set
namespace Bruckman
noncomputable section

theorem continuous_F (d : ℕ) : Continuous (F d) := by
  have hh : Continuous H := by
    have h := Real.continuous_mul_log
    rw [show H = (fun x => -(x * log x) - (1-x) * log (1-x)) by ext; simp [H]]
    exact h.neg.sub (h.comp (show Continuous (fun x : ℝ => 1 - x) by fun_prop))
  exact (continuous_id'.pow d).mul hh

def equation (d : ℕ) (x : ℝ) : Prop := (x - d / ((d:ℝ)+1)) * Real.log (1-x) - x * Real.log x = 0
def score (d : ℕ) (x : ℝ) := (d:ℝ) * (H x / x) + log (1-x) - log x

theorem H_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt H (log (1-x) - log x) x := by
  have hi := hasDerivAt_id' x
  have hc := (hasDerivAt_const x (1:ℝ)).sub hi
  have hh := (hi.neg.mul (hi.log hx.1.ne')).sub (hc.mul (hc.log (sub_pos.mpr hx.2).ne'))
  convert hh using 1
  all_goals first | rfl | (have h0 := hx.1.ne'; have h1 := (sub_pos.mpr hx.2).ne'; simp only [Pi.sub_apply, Pi.neg_apply]; field_simp; ring)

theorem score_deriv (d : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (score d) ((d:ℝ) * (log (1-x) / x^2) - 1/(1-x) - 1/x) x := by
  have hi := hasDerivAt_id' x
  have hc := (hasDerivAt_const x (1:ℝ)).sub hi
  have hh := ((((H_deriv hx).div hi hx.1.ne').const_mul (d:ℝ)).add
    (hc.log (sub_pos.mpr hx.2).ne')).sub (hi.log hx.1.ne')
  convert hh using 1
  all_goals first | rfl | (simp only [H, Pi.sub_apply]; ring)

theorem score_strict (d : ℕ) : StrictAntiOn (score d) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · exact fun x hx => (score_deriv d hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(score_deriv d hx).deriv]
    have h0 := hx.1
    have h1 := sub_pos.mpr hx.2
    have h := Real.log_neg h1 (by linarith)
    have h' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) d)
      (div_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg x))
    exact sub_neg_of_lt (lt_of_le_of_lt (sub_nonpos.mpr (h'.trans (by positivity))) (by positivity))

theorem F_deriv (d : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (F d) (x^d * score d x) x := by
  have hh := ((hasDerivAt_id' x).pow d).mul (H_deriv hx)
  convert hh using 1
  all_goals first | rfl | (have h0 := hx.1.ne'; cases d <;> simp [score,pow_succ] <;> field_simp <;> ring)

theorem score_iff (d : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    score d x = 0 ↔ equation d x := by
  have h0 := hx.1.ne'
  have h1 : (d:ℝ)+1 ≠ 0 := by positivity
  have e : x * score d x = ((d:ℝ)+1) * ((x - d / ((d:ℝ)+1)) * Real.log (1-x) - x * Real.log x) := by
    unfold score H
    field_simp
    ring
  unfold equation
  rw [← mul_eq_zero_iff_left h0, e, mul_eq_zero_iff_left h1]

theorem score_max (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hm : ∀ y ∈ Icc (0:ℝ) 1, F d y ≤ F d x) : x ∈ Ioo (0:ℝ) 1 ∧ score d x = 0 := by
  have hp : 0 < F d x := by
    apply lt_of_lt_of_le _ (hm (1/2) (by constructor <;> norm_num))
    apply mul_pos (by positivity)
    unfold H
    have h := Real.log_neg (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    linarith
  have hi : x ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact hx.1.lt_of_ne (by intro e; subst x; simp [F,H] at hp)
    · exact hx.2.lt_of_ne (by intro e; subst x; simp [F,H] at hp)
  have hl : IsLocalMax (F d) x := by
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with y hy using hm y hy
  exact ⟨hi, (mul_eq_zero.mp (hl.hasDerivAt_eq_zero (F_deriv d hi))).resolve_left (pow_ne_zero _ hi.1.ne')⟩

theorem unique_root (d : ℕ) : ∃ x ∈ Set.Ioo (0:ℝ) 1, equation d x ∧
    (∀ y ∈ Set.Ioo (0:ℝ) 1, equation d y → y = x) ∧
    (∀ y ∈ Set.Icc (0:ℝ) 1, y ≠ x → F d y < F d x) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    (continuous_F d).continuousOn
  have hm' : ∀ y ∈ Icc (0:ℝ) 1, F d y ≤ F d x := fun _ hy => hm hy
  obtain ⟨hi,hs⟩ := score_max d hx hm'
  refine ⟨x,hi,(score_iff d hi).mp hs,?_,?_⟩
  · intro y hy he
    exact (score_strict d).injOn hy hi (((score_iff d hy).mpr he).trans hs.symm)
  · intro y hy hn
    by_contra! he
    obtain ⟨hi',hs'⟩ := score_max d hy (fun z hz => (hm' z hz).trans he)
    exact hn ((score_strict d).injOn hi' hi (hs'.trans hs.symm))
end
end Bruckman
