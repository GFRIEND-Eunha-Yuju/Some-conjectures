import Digits

namespace Smith
open Filter Topology

theorem sparse_window (a b n w : ℕ → ℕ) (hw : ∀ k, 0 < w k) (hn : ∀ k, 0 < n k)
    (hb : Tendsto (fun k => (b k : ℝ) / w k) atTop (𝓝 0))
    (h : ∀ R : ℕ, 0 < R → ∃ C : ℕ, ∀ k ≥ R, a k ≤ 2*(n k/2^R) + C*b k)
    (hwn : w = n) : Tendsto (fun k => (a k : ℝ) / n k) atTop (𝓝 0) := by
  subst w
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun k =>
    hx.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨R, hR, hpow⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_gt_atTop (4 / ε)))).exists
  obtain ⟨C, hC⟩ := h R hR
  have hc : Tendsto (fun k => (C : ℝ) * ((b k : ℝ) / n k)) atTop (𝓝 0) := by
    simpa using hb.const_mul (C : ℝ)
  filter_upwards [eventually_ge_atTop R, hc.eventually (gt_mem_nhds (half_pos hε))] with k hk hk'
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have h1 : (a k : ℝ) ≤ 2 * ((n k / 2^R : ℕ) : ℝ) + C * (b k : ℝ) := by
    exact_mod_cast hC k hk
  have h2 : ((n k / 2^R : ℕ) : ℝ) * 2^R ≤ n k := by
    exact_mod_cast Nat.div_mul_le_self (n k) (2^R)
  have h3 : (2 : ℝ) / 2^R < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hpow
    nlinarith
  calc
    (a k : ℝ) / n k ≤ 2 / 2^R + (C : ℝ) * ((b k : ℝ) / n k) := by
      have hd := (le_div_iff₀ (by positivity : (0 : ℝ) < 2^R)).2 h2
      apply (div_le_iff₀ hn').2
      rw [add_mul, mul_assoc (C : ℝ), div_mul_cancel₀ _ hn'.ne']
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith
    _ < ε := by linarith

theorem sparse_cs (a b n w : ℕ → ℕ) (hw : ∀ k, 0 < w k) (hn : ∀ k, 0 < n k)
    (hb : Tendsto (fun k => (b k : ℝ) / w k) atTop (𝓝 0))
    (C : ℕ) (h : ∀ k, a k ^ 2 * w k ≤ b k * C * (n k)^2) :
    Tendsto (fun k => (a k : ℝ) / n k) atTop (𝓝 0) := by
  have hc : Tendsto (fun k => (C : ℝ) * ((b k : ℝ) / w k)) atTop (𝓝 0) := by
    simpa using hb.const_mul (C : ℝ)
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun k =>
    hx.trans_le (by positivity), ?_⟩
  intro ε hε
  filter_upwards [hc.eventually (gt_mem_nhds (pow_pos hε 2))] with k hk
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hw' : (0 : ℝ) < w k := by exact_mod_cast hw k
  have hh : ((a k : ℝ) / n k)^2 ≤ C * ((b k : ℝ) / w k) := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hw', mul_comm (C : ℝ)]
    exact_mod_cast h k
  nlinarith

end Smith

