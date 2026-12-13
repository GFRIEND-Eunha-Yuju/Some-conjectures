import WalshConv
import WalshTail
import WalshMainSum
import WalshIneq
import WalshShift

namespace Walsh
open Filter Topology Finset

/-- Analytic form of the centre insertion argument. -/
theorem centre_convolution
    (r b c u : ℕ → ℝ) (B C D L : ℕ → ℕ → ℝ) (H : ℕ → ℕ)
    (ρ Cr Cu : ℝ)
    (hr : ∀ n, 0 ≤ r n) (hr0 : r 0 = 0) (hr1 : 0 < r 1) (hr2 : 0 < r 2)
    (hB : ∀ n h, 0 ≤ B n h) (hC : ∀ n h, 0 ≤ C n h) (hD : ∀ n h, 0 ≤ D n h)
    (hzB : ∀ n h, n ≤ h → B n h = 0) (hzC : ∀ n h, n ≤ h → C n h = 0)
    (hb : ∀ n, b n = ∑ h ∈ range (n+1), B n h)
    (hc : ∀ n, c n = ∑ h ∈ range (n+1), C n h)
    (hL : ∀ n h, L n h = ∑ j ∈ range (h+1), D n j)
    (hu : ∀ n, u n = b n + c n)
    (bD : ∀ n h, B n h ≤ D (n+1) (h+1))
    (cD : ∀ n h, C n h ≤ D n h)
    (il : ∀ n h, ∑ k ∈ (range (n+1)).filter (fun k => k ≤ h+1),
       r k * B (n-k) h ≤ C n (h+1))
    (iu : ∀ n h, C n (h+1) ≤ ∑ k ∈ range (n+1), r k * B (n-k) h)
    (hρ : 0 < ρ)
    (hs : HasSum (fun k => r k * ρ^k) 1)
    (hCu : 0 < Cu)
    (hrl : Tendsto (fun n => r n * ρ^n * (n:ℝ)^(3/2:ℝ)) atTop (𝓝 Cr))
    (hul : Tendsto (fun n => u n * ρ^n * (n:ℝ)^(5/2:ℝ)) atTop (𝓝 Cu))
    (hH : Monotone H) (hH' : Tendsto H atTop atTop)
    (hshort : Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n * L n (H n)) atTop (𝓝 0))
    (htall : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) < (n:ℝ)^(3/4:ℝ) →
      bt B m (H n) * ρ^m ≤ 1/(n:ℝ)^4) :
    Tendsto (normCount ρ b) atTop (𝓝 (Cu/2)) ∧
    Tendsto (normCount ρ c) atTop (𝓝 (Cu/2)) ∧
    Tendsto (fun n => c n / b n) atTop (𝓝 1) := by
  let R := fun k => r k * ρ^k
  let U := fun k => u k * ρ^k
  let T := fun n m => bt B m (H n) * ρ^m
  let g := fun m => bt B m (H m)
  let p := normCount ρ b
  let conv := fun n : ℕ => ∑' k, R k * p (n-k)
  have hR (k) : 0 ≤ R k := mul_nonneg (hr k) (pow_nonneg hρ.le _)
  have hbn (n) : 0 ≤ b n := by rw [hb]; exact sum_nonneg fun h _ => hB n h
  have hbu (n) : b n ≤ u n := by
    rw [hu, hc]
    exact le_add_of_nonneg_right (sum_nonneg fun h _ => hC n h)
  have hU (k) : 0 ≤ U k := mul_nonneg ((hbn _).trans (hbu _)) (pow_nonneg hρ.le _)
  have hT (n m) : 0 ≤ T n m :=
    mul_nonneg (bt_nonneg hB _ _) (pow_nonneg hρ.le _)
  obtain ⟨X,hX⟩ := weighted_bound _ _ hrl
  obtain ⟨Y,hY⟩ := weighted_bound _ _ hul
  let Z := max 0 (max X Y)
  have hZ : 0 ≤ Z := le_max_left _ _
  have br (j) : R j * (j:ℝ)^(3/2:ℝ) ≤ Z :=
    (le_abs_self _).trans ((hX j).trans ((le_max_left X Y).trans (le_max_right _ _)))
  have bu (j) : U j * (j:ℝ)^(5/2:ℝ) ≤ Z :=
    (le_abs_self _).trans ((hY j).trans ((le_max_right X Y).trans (le_max_right _ _)))
  have bound (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (hvu : ∀ n, v n ≤ u n) :
      ∃ A, ∀ n, |normCount ρ v n| ≤ A := by
    refine ⟨Z,fun n => ?_⟩
    unfold normCount
    rw [abs_of_nonneg (mul_nonneg (by positivity) (hv n))]
    refine (mul_le_mul_of_nonneg_left (hvu n) (by positivity :
      0 ≤ (n:ℝ)^(5/2:ℝ) * ρ^n)).trans ?_
    convert bu n using 1
    unfold U
    ring
  have hp := bound b hbn hbu
  have hg := bound g (fun m => bt_nonneg hB _ _) (fun m => (bt_le hB hb _ _).trans (hbu m))
  have hsc := shift_c C D L H ρ hC hD cD hL hρ hshort
  have hsb := shift_b B D L H ρ hB hD bD hL hρ hH hshort
  have hgl : Tendsto (fun m => normCount ρ b m - normCount ρ g m) atTop (𝓝 0) := by
    apply hsb.congr'
    filter_upwards with m
    unfold normCount g
    rw [← mul_sub, bt_compl hb]
  have hhalf : Tendsto (fun n : ℕ => H (n/2)) atTop atTop := by
    refine hH'.comp (tendsto_atTop.2 ?_ : Tendsto (fun n : ℕ => n/2) atTop atTop)
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with n hn using by omega
  have hlo := mainSum_conv ρ r b g id (fun n => H (n/2)) hR hs hp hg hgl hhalf
  have hhi := mainSum_conv ρ r b b (fun _ => 0) id hR hs hp hp
    (by simp) tendsto_id
  have hla : Tendsto (largeSum R U) atTop (𝓝 0) := tail_large R U Z hZ hR hU br bu
  have hsm : Tendsto (smallSum R T) atTop (𝓝 0) := tail_small R T Z hZ hR hT br htall
  have hupp := ((hsc.add hhi).add hla).add hsm
  simp only [add_zero] at hupp
  have hdiff : Tendsto (fun n => normCount ρ c n - conv n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hupp ?_ ?_
    · intro n
      apply sub_le_sub_right
      exact mul_le_mul_of_nonneg_left (ineq_lower hr hB hC hzC hc il hH n) (by positivity)
    · intro n
      have h := mul_le_mul_of_nonneg_left (ineq_upper hzB hc iu H n)
        (by positivity : 0 ≤ (n:ℝ)^(5/2:ℝ) * ρ^n)
      rw [mul_add] at h
      have hh := split_cost ρ r b u (fun i m => bt B m (H i)) n hρ hr
        (fun m => bt_le hB hb m (H n)) hbu
      have he : mainSum ρ r b (fun _ => 0) (fun _ => 0) n =
          mainSum ρ r b (fun _ => 0) id n := by simp [mainSum]
      rw [he] at hh
      change normCount ρ c n - conv n ≤ _ + (mainSum ρ r b (fun _ => 0) id n -
        conv n) + largeSum R U n + smallSum R T n
      unfold normCount
      unfold R U T
      linarith only [h,hh]
  have hu' : Tendsto (normCount ρ u) atTop (𝓝 Cu) := by
    apply hul.congr'
    filter_upwards with n
    unfold normCount
    ring
  have hsum (n) : normCount ρ u n = p n + normCount ρ c n := by
    unfold p normCount
    rw [hu,mul_add]
  have hlim : Tendsto (fun n => p n + conv n) atTop (𝓝 Cu) := by
    have h := hu'.sub hdiff
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    rw [hsum]
    ring
  have hb' : Tendsto p atTop (𝓝 (Cu/2)) := conv_limit R p hR (by simp [R,hr0])
    (mul_pos hr1 (pow_pos hρ _)) (mul_pos hr2 (pow_pos hρ _)) hs hp Cu hlim
  have hc' : Tendsto (normCount ρ c) atTop (𝓝 (Cu/2)) := by
    have h := hu'.sub hb'
    rw [show Cu-Cu/2=Cu/2 by ring] at h
    apply h.congr'
    filter_upwards with n
    rw [hsum,add_sub_cancel_left]
  refine ⟨hb',hc',?_⟩
  have hn : Cu/2 ≠ 0 := by positivity
  have h := hc'.div hb' hn
  rw [div_self hn] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  unfold p normCount
  exact mul_div_mul_left _ _ (show (n:ℝ)^(5/2:ℝ) * ρ^n ≠ 0 by positivity)

end Walsh
