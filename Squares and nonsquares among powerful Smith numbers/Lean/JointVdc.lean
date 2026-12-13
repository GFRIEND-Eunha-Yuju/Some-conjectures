import Mathlib
open Filter Topology ComplexConjugate Finset
namespace Smith
namespace Vdc

noncomputable def av (n : ℕ) (g : ℕ → ℂ) := (n : ℂ)⁻¹ * ∑ m ∈ range n, g m
noncomputable def energy (n : ℕ) (g : ℕ → ℂ) := (n : ℝ)⁻¹ * ∑ m ∈ range n, ‖g m‖ ^ 2

theorem bound (n d : ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖av n (fun m => f (m + d)) - av n f‖ ≤ 2 * ((d : ℝ) / n) := by
  have help (j : ℕ) : ‖∑ m ∈ range d, f (j + m)‖ ≤ (d : ℝ) := by
    apply le_trans (norm_sum_le _ _)
    simpa using sum_le_sum (s := range d) (fun m _ => hf (j + m))
  have e : (∑ m ∈ range n, f (m + d)) - ∑ m ∈ range n, f m =
      (∑ m ∈ range d, f (n + m)) - ∑ m ∈ range d, f (0 + m) := by
    have h := sum_range_add f d n
    rw [Nat.add_comm d n, sum_range_add f n d] at h
    simp only [Nat.zero_add]
    simp_rw [Nat.add_comm _ d]
    linear_combination -h
  unfold av
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, e]
  calc
    _ ≤ (n : ℝ)⁻¹ * ((d : ℝ) + d) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (help _) (help _))) (by positivity)
    _ = _ := by ring

variable (N R : ℕ → ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ k m, ‖f k m‖ ≤ 1)
    (hr : Tendsto (fun k => (R k : ℝ) / N k) atTop (𝓝 0))
    (hc : ∀ b : ℕ, 0 < b → Tendsto (fun k => av (N k) (fun m =>
      f k m * conj (f k (m + b * R k)))) atTop (𝓝 0))

include hf hr in
theorem shift (i : ℕ) :
    Tendsto (fun k => av (N k) (fun m => f k (m + i * R k)) - av (N k) (f k)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun k => bound (N k) (i * R k) (f k) (hf k))
  simpa only [Nat.cast_mul, mul_div_assoc, mul_zero] using
    (hr.const_mul (i : ℝ)).const_mul (2 : ℝ)

theorem energy_le (n : ℕ) (g : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) : energy n g ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, energy]
  have h : ∑ m ∈ range n, ‖g m‖ ^ 2 ≤ (n : ℝ) := by
    have j (m : ℕ) : ‖g m‖ ^ 2 ≤ 1 := by nlinarith [hg m, norm_nonneg (g m)]
    simpa using sum_le_sum (s := range n) (fun m _ => j m)
  unfold energy
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast hn))

theorem energy_add (n : ℕ) (u g : ℕ → ℂ) :
    energy n (fun m => u m + g m) = energy n u + energy n g +
      2 * (av n (fun m => u m * conj (g m))).re := by
  have h (m : ℕ) : ‖u m + g m‖ ^ 2 =
      ‖u m‖ ^ 2 + ‖g m‖ ^ 2 + 2 * (u m * conj (g m)).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold energy av
  simp_rw [h, sum_add_distrib, ← mul_sum]
  rw [show (n : ℂ)⁻¹ = ((n : ℝ)⁻¹ : ℝ) by simp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum]
  ring

theorem mean_sq_le (n : ℕ) (u : ℕ → ℂ) : ‖av n u‖ ^ 2 ≤ energy n u := by
  unfold av energy
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have h : ‖∑ m ∈ range n, u m‖ ^ 2 ≤ (n : ℝ) * ∑ m ∈ range n, ‖u m‖ ^ 2 := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
    simpa using sq_sum_le_card_mul_sum_sq (s := range n) (f := fun m => ‖u m‖)
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  exact le_of_eq (by field_simp)

noncomputable def block (H k m : ℕ) : ℂ := ∑ i ∈ range H, f k (m + i * R k)

include hf hr in
theorem avg_block (H : ℕ) :
    Tendsto (fun k => av (N k) (block R f H k) - H * av (N k) (f k)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range H) (fun i _ => shift N R f hf hr i)
  suffices ∀ k, av (N k) (block R f H k) - H * av (N k) (f k) =
      ∑ i ∈ range H, (av (N k) (fun m => f k (m + i * R k)) - av (N k) (f k)) by
    simp_rw [this]
    simpa using h
  intro k
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  unfold block av
  rw [sum_comm (s := range (N k)), mul_sum]

include hf hr hc
theorem cross (H : ℕ) :
    Tendsto (fun k => av (N k) (fun m => block R f H k m * conj (f k (m + H * R k))))
      atTop (𝓝 0) := by
  have g (i : ℕ) (hi : i ∈ range H) :
      Tendsto (fun k => av (N k) (fun m => f k (m + i * R k) * conj (f k (m + H * R k))))
        atTop (𝓝 0) := by
    have hpos : 0 < H-i := Nat.sub_pos_of_lt (mem_range.mp hi)
    have hh := shift N R (fun k m => f k m * conj (f k (m + (H-i) * R k)))
      (by
        intro k m
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hf k _)).trans (hf k m)) hr i
    have he (m k : ℕ) : m + i * R k + (H-i) * R k = m + H * R k := by
      rw [add_assoc, ← add_mul, Nat.add_sub_of_le (Nat.le_of_lt (mem_range.mp hi))]
    simpa only [he, sub_add_cancel, zero_add] using hh.add (hc (H-i) hpos)
  have hh := tendsto_finsetSum (range H) g
  simp only [sum_const_zero] at hh
  convert hh using 1
  funext k
  unfold block av
  simp_rw [sum_mul]
  rw [sum_comm (s := range (N k)), mul_sum]

theorem ev_energy (H : ℕ) :
    ∀ᶠ k in atTop, energy (N k) (block R f H k) ≤ 2 * H := by
  induction H with
  | zero => exact Eventually.of_forall (by intro k; simp [energy, block])
  | succ H ih =>
    have h := (cross N R f hf hr hc H).norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1/2 by simp))
    filter_upwards [ih, h] with k hk hck
    have e : block R f (H + 1) k = fun m => block R f H k m + f k (m + H * R k) := by
      funext m
      simp only [block, sum_range_succ]
    rw [e, energy_add, Nat.cast_succ]
    have hh := energy_le (N k) (fun m => f k (m + H * R k)) (fun m => hf k _)
    have hc' := Complex.re_le_norm (av (N k) (fun m =>
      block R f H k m * conj (f k (m + H * R k))))
    linarith

theorem single :
    Tendsto (fun k => av (N k) (f k)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨H, hH⟩ := exists_nat_gt (2 / (ε/2)^2)
  have hp : 0 < (H:ℝ) := lt_trans (by positivity) hH
  have h1 : 2 * (H:ℝ) < ((H:ℝ) * (ε/2))^2 := by
    have j := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hH) hp
    nlinarith
  have h2 := (avg_block N R f hf hr H).norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < (H:ℝ) * (ε/2) by rw [norm_zero]; positivity))
  filter_upwards [ev_energy N R f hf hr hc H, h2] with k hk h
  simp only [dist_zero_right]
  have j := (mean_sq_le _ _).trans_lt (lt_of_le_of_lt hk h1)
  have l' := norm_sub_norm_le ((H:ℂ) * av (N k) (f k)) (av (N k) (block R f H k))
  rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at l'
  apply lt_of_mul_lt_mul_left _ hp.le
  have h3 : ‖av (N k) (block R f H k)‖ < (H:ℝ) * (ε/2) := by
    exact lt_of_not_ge (fun hh => j.not_ge (pow_le_pow_left₀ (by positivity) hh 2))
  linarith

end Vdc
open Vdc

theorem vdc (f : ℕ → ℕ → ℂ) (N R : ℕ → ℕ) (hf : ∀ k m, ‖f k m‖ ≤ 1)
    (hN : Tendsto N atTop atTop) (hR : Tendsto (fun k => (R k : ℝ) / (N k : ℝ)) atTop (nhds 0))
    (hc : ∀ h b : ℕ, 0 < h → 0 < b → Tendsto (fun k => (N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k),
      f k m * conj (f k (m+h)) * conj (f k (m+b*R k)) * f k (m+h+b*R k)) atTop (nhds 0)) :
    Tendsto (fun k => (N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), f k m) atTop (nhds 0) := by
  apply single N (fun _ => 1) f hf
  · simp only [Nat.cast_one, one_div]
    exact (tendsto_natCast_atTop_atTop.comp hN : Tendsto (fun k => (N k : ℝ)) atTop atTop).inv_tendsto_atTop
  intro h hh
  simp only [mul_one]
  refine single N R (fun k m => f k m * conj (f k (m+h))) ?_ hR ?_
  · intro k m
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf k _)).trans (hf k m)
  · intro b hb
    have he (m k : ℕ) : m + b * R k + h = m + h + b * R k := by omega
    simpa only [av, map_mul, starRingEnd_apply, star_star, he, ← mul_assoc] using hc h b hh hb
end Smith

