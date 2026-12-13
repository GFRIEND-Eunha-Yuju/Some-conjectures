import WalshIneq
import WalshSplit
open Filter Topology Finset
namespace Walsh

variable {B C : ℕ → ℕ → ℝ} {b c r : ℕ → ℝ} {H : ℕ → ℕ} {ρ Cu : ℝ}

noncomputable def decor (B : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (n k : ℕ) :=
  bt B (n-k) k / c n

theorem decor_limit (hρ : 0 < ρ) (hCu : 0 < Cu)
    (hB : ∀ m h, 0 ≤ B m h)
    (hb : ∀ m, b m = ∑ h ∈ range (m+1), B m h)
    (hH : Tendsto H atTop atTop)
    (hb' : Tendsto (normCount ρ b) atTop (𝓝 (Cu/2)))
    (hc' : Tendsto (normCount ρ c) atTop (𝓝 (Cu/2)))
    (ht : Tendsto (normCount ρ (fun m => b m - bt B m (H m))) atTop (𝓝 0))
    (k : ℕ) : Tendsto (fun n => decor B c n k) atTop (𝓝 (ρ^k)) := by
  have hm : Tendsto (normCount ρ (fun m => bt B m k)) atTop (𝓝 (Cu/2)) := by
    have hl := hb'.sub ht
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hb' ?_ ?_
    · filter_upwards [hH.eventually (eventually_ge_atTop k)] with m hm
      unfold normCount
      rw [mul_sub, sub_sub_cancel]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hB _ h)
      intro h hh
      exact mem_filter.mpr ⟨(mem_filter.mp hh).1,hm.trans (mem_filter.mp hh).2⟩
    · filter_upwards with m
      exact mul_le_mul_of_nonneg_left (bt_le hB hb m k) (by positivity)
  have hsub : Tendsto (fun n : ℕ => n-k) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a+k)] with n hn using by omega
  have hrat : Tendsto (fun n : ℕ => (n:ℝ) / ((n-k:ℕ):ℝ)) atTop (𝓝 1) := by
    have ht' : Tendsto (fun n : ℕ => ((n-k:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hsub
    have v : Tendsto (fun n : ℕ => 1 + (k:ℝ) / ((n-k:ℕ):ℝ)) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ht')
    rw [add_zero] at v
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hh : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
    field_simp
    rw [Nat.cast_sub hn.le]
    ring
  have hpow : Tendsto (fun n : ℕ => ((n:ℝ) / ((n-k:ℕ):ℝ))^(5/2:ℝ)) atTop (𝓝 1) := by
    simpa using hrat.rpow_const (p := (5/2:ℝ)) (Or.inl one_ne_zero)
  have hz : 0 < Cu/2 := by positivity
  have h := ((hpow.mul ((hm.comp hsub).div hc' hz.ne')).mul_const (ρ^k))
  rw [div_self hz.ne', one_mul, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  have hn' : 0 < n := by omega
  have hm' : 0 < n-k := by omega
  simp only [Pi.div_apply, Function.comp_apply, normCount, decor]
  rw [Real.div_rpow (by positivity) (by positivity)]
  have hp : ρ^n = ρ^(n-k)*ρ^k := by rw [← pow_add, Nat.sub_add_cancel hn.le]
  rw [hp]
  by_cases hc : c n = 0
  · simp [hc]
  field_simp

theorem decor_le (hr : ∀ k, 0 ≤ r k) (hB : ∀ m h, 0 ≤ B m h)
    (hC : ∀ m h, 0 ≤ C m h) (h0 : ∀ m h, m ≤ h → C m h = 0)
    (hc : ∀ m, c m = ∑ h ∈ range (m + 1), C m h)
    (hl : ∀ n h, ∑ k ∈ (range (n + 1)).filter (· ≤ h + 1),
      r k * B (n - k) h ≤ C n (h + 1)) (n : ℕ) :
    ∑ k ∈ range (n+1), r k * bt B (n-k) k ≤ c n := by
  calc
    _ ≤ ∑ k ∈ range (n+1), ∑ h ∈ range (n + 1),
          if k ≤ h + 1 then r k * B (n - k) h else 0 := by
      refine sum_le_sum fun k hk => ?_
      rw [bt, mul_sum, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro h hh
        obtain ⟨hh1,hh2⟩ := mem_filter.mp hh
        simp only [mem_range] at hh1
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
      · exact fun h _ _ => mul_nonneg (hr k) (hB _ h)
    _ ≤ ∑ h ∈ range (n + 1), C n (h + 1) := by
      rw [sum_comm]
      refine sum_le_sum fun h _ => ?_
      rw [← sum_filter]
      exact hl n h
    _ ≤ c n := by
      have e := sum_range_succ' (C n) (n + 1)
      rw [sum_range_succ (C n) (n + 1), h0 n (n + 1) (by omega), add_zero] at e
      rw [hc, e]
      exact le_add_of_nonneg_right (hC _ _)

theorem decor_total (hr : ∀ k, 0 ≤ r k) (hB : ∀ m h, 0 ≤ B m h)
    (hC : ∀ m h, 0 ≤ C m h) (h0 : ∀ m h, m ≤ h → C m h = 0)
    (hc : ∀ m, c m = ∑ h ∈ range (m + 1), C m h)
    (hl : ∀ n h, ∑ k ∈ (range (n + 1)).filter (· ≤ h + 1),
      r k * B (n - k) h ≤ C n (h + 1))
    (hs : HasSum (fun k => r k * ρ^k) 1)
    (hq : ∀ k, Tendsto (fun n => decor B c n k) atTop (𝓝 (ρ^k))) :
    Tendsto (fun n => ∑ k ∈ range (n+1), r k * decor B c n k) atTop (𝓝 1) := by
  have hc0 : ∀ n, 0 ≤ c n := by
    intro n
    rw [hc]
    exact sum_nonneg fun i _ => hC _ _
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨K,hK⟩ := (hs.tendsto_sum_nat.eventually (lt_mem_nhds ha)).exists
    have hfin : Tendsto (fun n => ∑ k ∈ range K, r k * decor B c n k)
        atTop (𝓝 (∑ k ∈ range K, r k * ρ^k)) :=
      tendsto_finsetSum _ (fun k _ => (hq k).const_mul (r k))
    filter_upwards [hfin.eventually (lt_mem_nhds hK), eventually_ge_atTop K] with n hn hKn
    refine lt_of_lt_of_le hn (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_)
    exact fun k _ _ => mul_nonneg (hr k) (div_nonneg (bt_nonneg hB _ _) (hc0 _))
  · intro a ha
    filter_upwards with n
    simp only [decor, ← mul_div_assoc, ← Finset.sum_div]
    by_cases hn : c n = 0
    · rw [hn, div_zero]; linarith
    exact lt_of_le_of_lt ((div_le_one (lt_of_le_of_ne (hc0 n) (Ne.symm hn))).mpr
      (decor_le hr hB hC h0 hc hl n)) ha
/-- Any assignment agreeing with the recoverable decorations can differ
only by the vanishing residual mass. -/
theorem decor_squeeze (k : ℕ) (p : ℕ → ℝ)
    (hq : Tendsto (fun n => decor B c n k) atTop (𝓝 (ρ^k)))
    (ht : Tendsto (fun n => ∑ i ∈ range (n+1), r i * decor B c n i) atTop (𝓝 1))
    (hl : ∀ᶠ n in atTop, decor B c n k ≤ p n)
    (hu : ∀ᶠ n in atTop, p n ≤ decor B c n k + (1 - ∑ i ∈ range (n+1), r i * decor B c n i)) :
    Tendsto p atTop (𝓝 (ρ^k)) := by
  have hp := hq.add (ht.const_sub 1)
  rw [sub_self, add_zero] at hp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hq hp hl hu
end Walsh


