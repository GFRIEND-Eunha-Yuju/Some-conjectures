import WalshAsymptotic
import WalshOff
import WalshWeighted
import WalshErr
import WalshMetric

namespace Walsh
open Filter Topology Finset

/-- A bounded statistic may be used in the centre decomposition whenever
the insertion changes it by at most its prescribed local error. -/
theorem weighted_parity (ρ Cu : ℝ) (r b c : ℕ → ℝ)
    (B C BF CF : ℕ → ℕ → ℝ) (H : ℕ → ℕ) (bF cF : ℕ → ℝ)
    (L a : ℝ) (hL : 0 ≤ L) (hρ : 0 < ρ) (hCu : 0 < Cu)
    (hr : ∀ n, 0 ≤ r n) (hr0 : r 0 = 0) (hr1 : 0 < r 1) (hr2 : 0 < r 2)
    (hB : ∀ n h, 0 ≤ B n h) (hC : ∀ n h, 0 ≤ C n h)
    (hzB : ∀ n h, n ≤ h → B n h = 0) (hzC : ∀ n h, n ≤ h → C n h = 0)
    (hb : ∀ n, b n = ∑ h ∈ range (n+1), B n h)
    (hc : ∀ n, c n = ∑ h ∈ range (n+1), C n h)
    (hBF : ∀ n h, 0 ≤ BF n h) (hCF : ∀ n h, 0 ≤ CF n h)
    (hBB : ∀ n h, BF n h ≤ B n h) (hCC : ∀ n h, CF n h ≤ C n h)
    (hbF : ∀ n, bF n = ∑ h ∈ range (n+1), BF n h)
    (hcF : ∀ n, cF n = ∑ h ∈ range (n+1), CF n h)
    (hl : ∀ n h, ∑ k ∈ (range (n+1)).filter (· ≤ h+1),
      r k * max 0 (BF (n-k) h - metricErr L n k * B (n-k) h) ≤ CF n (h+1))
    (hu : ∀ n h, CF n (h+1) ≤ ∑ k ∈ range (n+1),
      r k * (if 2*k ≤ n then BF (n-k) h + metricErr L n k * B (n-k) h
            else B (n-k) h))
    (hs : HasSum (fun k => r k * ρ^k) 1)
    (hH : Monotone H) (hH' : Tendsto H atTop atTop)
    (hbl : Tendsto (normCount ρ b) atTop (𝓝 (Cu/2)))
    (hcl : Tendsto (normCount ρ c) atTop (𝓝 (Cu/2)))
    (hsc : Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
      ∑ h ∈ (range (n+1)).filter (· ≤ H n), C n h) atTop (𝓝 0))
    (hsb : Tendsto (normCount ρ (fun m => b m - bt B m (H m))) atTop (𝓝 0))
    (hoff : Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
      ∑ k ∈ (range (n+1)).filter (fun k => n < 2*k),
        r k * bt B (n-k) (H n)) atTop (𝓝 0))
    (hmean : Tendsto (fun n => (bF n + cF n) / (b n + c n)) atTop (𝓝 a)) :
    Tendsto (fun n => bF n / b n) atTop (𝓝 a) ∧
    Tendsto (fun n => cF n / c n) atTop (𝓝 a) := by
  let R := fun k => r k * ρ^k
  let g := fun m => bt BF m (H m)
  let p := normCount ρ bF
  let conv := fun n : ℕ => ∑' k, R k * p (n-k)
  let e := fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
    ∑ k ∈ (range (n+1)).filter (fun k => 2*k ≤ n), r k * (metricErr L n k * b (n-k))
  have hR (k) : 0 ≤ R k := mul_nonneg (hr k) (pow_nonneg hρ.le _)
  have hbn (n) : 0 ≤ bF n := by rw [hbF]; exact sum_nonneg fun h _ => hBF n h
  have hbu (n) : bF n ≤ b n := by rw [hbF,hb]; exact sum_le_sum fun h _ => hBB n h
  obtain ⟨X,hX⟩ := weighted_bound _ _ hbl
  have bound (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (hvu : ∀ n, v n ≤ b n) :
      ∃ A, ∀ n, |normCount ρ v n| ≤ A := by
    refine ⟨X,fun n => ?_⟩
    unfold normCount
    rw [abs_of_nonneg (mul_nonneg (by positivity) (hv n))]
    exact (mul_le_mul_of_nonneg_left (hvu n) (by positivity :
      0 ≤ (n:ℝ)^(5/2:ℝ) * ρ^n)).trans ((le_abs_self _).trans (hX n))
  have hp := bound bF hbn hbu
  have hg := bound g (fun m => bt_nonneg hBF _ _) (fun m => (bt_le hBF hbF _ _).trans (hbu m))
  have hgl : Tendsto (fun m => normCount ρ bF m - normCount ρ g m) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => ?_) (fun m => ?_) hsb
    · unfold normCount g
      rw [← mul_sub]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (bt_le hBF hbF _ _))
    · unfold normCount g
      simp only [← mul_sub, bt_compl hbF, bt_compl hb]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => hBB _ h) (by positivity)
  have hhalf : Tendsto (fun n : ℕ => H (n/2)) atTop atTop := by
    refine hH'.comp (tendsto_atTop.2 ?_ : Tendsto (fun n : ℕ => n/2) atTop atTop)
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with n hn using by omega
  have he : Tendsto e atTop (𝓝 0) := err_limit ρ r b (metricErr L) X 1
    ((abs_nonneg _).trans (hX 0)) (by norm_num) hX
    (metricErr_nonneg hL) (metricErr_le L) (metricErr_tendsto hL) hs hR
  have hlo := (mainSum_conv ρ r bF g id (fun n => H (n/2)) hR hs hp hg hgl hhalf).sub he
  have hhi := mainSum_conv ρ r bF bF (fun _ => 0) id hR hs hp hp
    (by simp) tendsto_id
  have hupp := ((hsc.add hhi).add hoff).add he
  simp only [add_zero, sub_zero] at hupp hlo
  have hdiff : Tendsto (fun n => normCount ρ cF n - conv n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hupp ?_ ?_
    · intro n
      have hzCF (m h) (hm : m ≤ h) : CF m h = 0 :=
        le_antisymm ((hCC _ _).trans (hzC _ _ hm).le) (hCF _ _)
      have h := mul_le_mul_of_nonneg_left
        (weighted_lower hr hB hCF hzCF hb hcF (metricErr_nonneg hL) hl hH n)
        (by positivity : 0 ≤ (n:ℝ)^(5/2:ℝ) * ρ^n)
      rw [mul_add] at h
      unfold mainSum e conv p R normCount
      simp only [id_eq]
      linarith only [h]
    · intro n
      have h := mul_le_mul_of_nonneg_left
        (weighted_upper hr hB hBF hBB hCC hzB hb hbF hcF (metricErr_nonneg hL) hu H n)
        (by positivity : 0 ≤ (n:ℝ)^(5/2:ℝ) * ρ^n)
      simp only [mul_add] at h
      unfold mainSum e conv p R normCount
      simp only [Nat.zero_le, and_true]
      linarith only [h]
  have htotal : Tendsto (fun n => p n + normCount ρ cF n) atTop (𝓝 (a*Cu)) := by
    have h := hmean.mul (hbl.add hcl)
    rw [show Cu/2+Cu/2=Cu by ring] at h
    apply h.congr'
    filter_upwards [(hbl.add hcl).eventually (lt_mem_nhds (by positivity :
      (0:ℝ)<Cu/2+Cu/2))] with n hn
    unfold p normCount
    have hne : b n + c n ≠ 0 := by
      intro hh
      unfold normCount at hn
      rw [← mul_add,hh,mul_zero] at hn
      exact lt_irrefl _ hn
    rw [← mul_add, ← mul_add]
    field_simp
  have hlim : Tendsto (fun n => p n + conv n) atTop (𝓝 (a*Cu)) := by
    have h := htotal.sub hdiff
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    ring
  have hb' : Tendsto p atTop (𝓝 (a*Cu/2)) := conv_limit R p hR (by simp [R,hr0])
    (mul_pos hr1 (pow_pos hρ _)) (mul_pos hr2 (pow_pos hρ _)) hs hp _ hlim
  have hc' : Tendsto (normCount ρ cF) atTop (𝓝 (a*Cu/2)) := by
    have h := htotal.sub hb'
    rw [show a*Cu-a*Cu/2=a*Cu/2 by ring] at h
    apply h.congr'
    filter_upwards with n
    rw [add_sub_cancel_left]
  have ratio (v w : ℕ → ℝ) (hv : Tendsto (normCount ρ v) atTop (𝓝 (a*Cu/2)))
      (hw : Tendsto (normCount ρ w) atTop (𝓝 (Cu/2))) :
      Tendsto (fun n => v n / w n) atTop (𝓝 a) := by
    have h := hv.div hw (by positivity)
    rw [show a*Cu/2/(Cu/2)=a by field_simp] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold normCount
    exact mul_div_mul_left _ _ (show (n:ℝ)^(5/2:ℝ) * ρ^n ≠ 0 by positivity)
  exact ⟨ratio bF b hb' hbl,ratio cF c hc' hcl⟩
end Walsh
