import Mathlib
open Filter Topology
namespace Walsh

theorem dom_limit (w p : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (hp : ∃ B, ∀ n, |p n| ≤ B) (hP : ∃ B, ∀ n k, |P n k| ≤ B)
    (hl : ∀ k, Tendsto (fun n => P n k - p (n-k)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑' k, w k * P n k) - ∑' k, w k * p (n-k)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hp
  obtain ⟨C,hC⟩ := hP
  have summ (x : ℕ → ℝ) (b : ℝ) (h : ∀ k, |x k| ≤ b) :
      Summable (fun k => w k * x k) := by
    refine Summable.of_norm_bounded (g := fun k => w k * b) (hs.summable.mul_right b) ?_
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
    exact mul_le_mul_of_nonneg_left (h k) (hw k)
  have h : Tendsto (fun n => ∑' k, (w k * P n k - w k * p (n-k))) atTop
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => w k * (C+B))
      (hs.summable.mul_right _) (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · simpa only [mul_zero, mul_sub] using (hl k).const_mul (w k)
    · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hC n k) (hB _))) (hw k)
  rw [tsum_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (summ (P n) C (hC n)).tsum_sub (summ (fun k => p (n-k)) B (fun k => hB _))

noncomputable def cut (p : ℕ → ℝ) (K H : ℕ → ℕ) (n k : ℕ) : ℝ :=
  if 2*k ≤ n ∧ K k ≤ H n then (n:ℝ)^(5/2:ℝ) / ((n-k:ℕ):ℝ)^(5/2:ℝ) * p (n-k) else 0

theorem cut_spec (p : ℕ → ℝ) (K H : ℕ → ℕ) (hp : ∃ B, ∀ n, |p n| ≤ B)
    (hH : Tendsto H atTop atTop) :
    (∃ B, ∀ n k, |cut p K H n k| ≤ B) ∧
    ∀ k, Tendsto (fun n => cut p K H n k - p (n-k)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hp
  have hB0 := (abs_nonneg _).trans (hB 0)
  constructor
  · refine ⟨(2:ℝ)^(5/2:ℝ) * B, fun n k => ?_⟩
    unfold cut
    split
    · next h =>
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(5/2:ℝ) / ((n-k:ℕ):ℝ)^(5/2:ℝ))]
        refine mul_le_mul ?_ (hB _) (abs_nonneg _) (by positivity)
        rw [← Real.div_rpow (by positivity) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        by_cases ht : n-k = 0
        · simp [ht]
        · apply (div_le_iff₀ (by positivity : 0 < ((n-k:ℕ):ℝ))).mpr
          exact_mod_cast (show n ≤ 2 * (n-k) by omega)
    · rw [abs_zero]; positivity
  · intro k
    have t : Tendsto (fun n : ℕ => ((n-k:ℕ):ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact tendsto_atTop.2 fun b => (eventually_ge_atTop (b+k)).mono fun n hn => by change b ≤ n - k; omega
    have u : Tendsto (fun n : ℕ => (n:ℝ) / ((n-k:ℕ):ℝ)) atTop (𝓝 1) := by
      have v : Tendsto (fun n : ℕ => 1 + (k:ℝ) / ((n-k:ℕ):ℝ)) atTop (𝓝 (1+0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop t)
      rw [add_zero] at v
      refine v.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      have hh : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
      field_simp
      rw [Nat.cast_sub hn.le]
      ring
    have v : Tendsto (fun n : ℕ => ((n:ℝ) / ((n-k:ℕ):ℝ))^(5/2:ℝ) - 1) atTop (𝓝 0) := by
      have z : Tendsto (fun n : ℕ => ((n:ℝ) / ((n-k:ℕ):ℝ))^(5/2:ℝ)) atTop (𝓝 ((1:ℝ) ^ (5/2:ℝ))) := u.rpow_const (Or.inl one_ne_zero)
      simpa using z.sub_const 1
    have l : Tendsto (fun n : ℕ => |((n:ℝ) / ((n-k:ℕ):ℝ))^(5/2:ℝ) - 1| * B) atTop (𝓝 0) := by
      simpa using v.abs.mul_const B
    refine squeeze_zero_norm' ?_ l
    filter_upwards [eventually_ge_atTop (2*k), hH.eventually (eventually_ge_atTop (K k))] with n hn hkn
    rw [cut, if_pos ⟨hn,hkn⟩, Real.norm_eq_abs, Real.div_rpow (by positivity) (by positivity)]
    rw [← sub_one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
end Walsh


