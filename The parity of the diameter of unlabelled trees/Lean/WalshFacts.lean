import WalshAssembly
import WalshWeightedAnalytic
import WalshDecor
import OtterMain
import TreeCounts

open Filter Topology Finset
namespace Walsh

/-- The estimates used for all test functions share the same normalisation. -/
structure Limits (ρ Cu : ℝ) : Prop where
  positive : 0 < ρ
  lt_one : ρ < 1
  positive_constant : 0 < Cu
  mass : HasSum (fun k => r k * ρ^k) 1
  bicentral : Tendsto (normCount ρ b) atTop (𝓝 (Cu/2))
  central : Tendsto (normCount ρ c) atTop (𝓝 (Cu/2))
  ratio : Tendsto (fun n => c n / b n) atTop (𝓝 1)
  short_c : Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
      ∑ h ∈ (range (n+1)).filter (· ≤ threshold n), cHeight n h) atTop (𝓝 0)
  short_b : Tendsto (normCount ρ (fun m => b m - bt bHeight m (threshold m))) atTop (𝓝 0)
  off : Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n *
      ∑ k ∈ (range (n+1)).filter (fun k => n < 2*k),
        r k * bt bHeight (n-k) (threshold n)) atTop (𝓝 0)

theorem existence : ∃ ρ Cu : ℝ, Limits ρ Cu := by
  obtain ⟨ρ,hρ,hρ',hs,Cr,Cu,hCr,hCu,hrl,hul⟩ :=
    Otter.otter r u r_zero r_one r_nonneg r_rec dissymmetry
  have hsht := short_estimate ρ hρ hρ' hs
  have htall := tall_estimate rHeight_upper bHeight_upper ρ Cr hρ hCr hs hrl
  have hrs (n j : ℕ) := (sum_rHeight n j).symm
  obtain ⟨hbl,hcl,hquot⟩ := centre_convolution r b c u bHeight cHeight rHeight rLe
    threshold ρ Cr Cu r_nonneg r_zero (by simp) (by rw [r_two]; norm_num)
    bHeight_nonneg cHeight_nonneg rHeight_nonneg bHeight_eq_zero cHeight_eq_zero
    (fun _ => rfl) (fun _ => rfl) hrs (fun _ => rfl)
    bHeight_shift cHeight_upper insert_lower insert_upper hρ hs hCu hrl hul
    threshold_mono threshold_diverges hsht htall
  refine ⟨ρ,Cu,hρ,hρ',hCu,hs,hbl,hcl,hquot,?_,?_,?_⟩
  · exact shift_c cHeight rHeight rLe threshold ρ cHeight_nonneg rHeight_nonneg
      cHeight_upper hrs hρ hsht
  · apply (shift_b bHeight rHeight rLe threshold ρ bHeight_nonneg rHeight_nonneg
      bHeight_shift hrs hρ threshold_mono hsht).congr'
    have hb (m : ℕ) : b m = ∑ h ∈ range (m+1), bHeight m h := rfl
    filter_upwards with n
    simp only [normCount, bt_compl hb]
  · let R := fun k => r k * ρ^k
    let U := fun k => u k * ρ^k
    let T := fun n m => bt bHeight m (threshold n) * ρ^m
    have hR (k) : 0 ≤ R k := mul_nonneg (r_nonneg k) (pow_nonneg hρ.le _)
    have hbn (n) : 0 ≤ b n := sum_nonneg fun h _ => bHeight_nonneg n h
    have hbu (n) : b n ≤ u n :=
      le_add_of_nonneg_right (sum_nonneg fun h _ => cHeight_nonneg n h)
    have hU (k) : 0 ≤ U k := mul_nonneg ((hbn _).trans (hbu _)) (pow_nonneg hρ.le _)
    have hT (n m) : 0 ≤ T n m :=
      mul_nonneg (bt_nonneg bHeight_nonneg _ _) (pow_nonneg hρ.le _)
    obtain ⟨X,hX⟩ := weighted_bound _ _ hrl
    obtain ⟨Y,hY⟩ := weighted_bound _ _ hul
    let Z := max 0 (max X Y)
    have hZ : 0 ≤ Z := le_max_left _ _
    have br (j) : R j * (j:ℝ)^(3/2:ℝ) ≤ Z :=
      (le_abs_self _).trans ((hX j).trans ((le_max_left X Y).trans (le_max_right _ _)))
    have bu (j) : U j * (j:ℝ)^(5/2:ℝ) ≤ Z :=
      (le_abs_self _).trans ((hY j).trans ((le_max_right X Y).trans (le_max_right _ _)))
    have hla : Tendsto (largeSum R U) atTop (𝓝 0) := tail_large R U Z hZ hR hU br bu
    have hsm : Tendsto (smallSum R T) atTop (𝓝 0) := tail_small R T Z hZ hR hT br htall
    have hh := hla.add hsm
    rw [add_zero] at hh
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hh
    · exact mul_nonneg (by positivity) (sum_nonneg fun k _ =>
        mul_nonneg (r_nonneg _) (bt_nonneg bHeight_nonneg _ _))
    · have hb (m : ℕ) : b m = ∑ h ∈ range (m+1), bHeight m h := rfl
      exact off_cost ρ r u (fun i m => bt bHeight m (threshold i)) n hρ r_nonneg
        (fun m => (bt_le bHeight_nonneg hb _ _).trans (hbu m))

theorem walsh : Tendsto (fun n => c n / b n) atTop (𝓝 1) := by
  obtain ⟨_,_,h⟩ := existence
  exact h.ratio

theorem residual_law :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasSum (fun k => r k * ρ^k) 1 ∧
      (∀ k, Tendsto (fun n => decor bHeight c n k) atTop (𝓝 (ρ^k))) ∧
      Tendsto (fun n => ∑ k ∈ range (n+1), r k * decor bHeight c n k) atTop (𝓝 1) := by
  obtain ⟨ρ,Cu,h⟩ := existence
  have hb (m : ℕ) : b m = ∑ j ∈ range (m+1), bHeight m j := rfl
  have hc (m : ℕ) : c m = ∑ j ∈ range (m+1), cHeight m j := rfl
  have hp := decor_limit h.positive h.positive_constant bHeight_nonneg hb
    threshold_diverges h.bicentral h.central h.short_b
  exact ⟨ρ,h.positive,h.lt_one,h.mass,hp,decor_total r_nonneg bHeight_nonneg
    cHeight_nonneg cHeight_eq_zero hc insert_lower h.mass hp⟩

/-- A transfer theorem for bounded test functions on rescaled trees. -/
theorem shape_transfer (BF CF : ℕ → ℕ → ℝ) (bF cF : ℕ → ℝ) (L a : ℝ)
    (hL : 0 ≤ L)
    (hBF : ∀ n h, 0 ≤ BF n h) (hCF : ∀ n h, 0 ≤ CF n h)
    (hBB : ∀ n h, BF n h ≤ bHeight n h) (hCC : ∀ n h, CF n h ≤ cHeight n h)
    (hbF : ∀ n, bF n = ∑ h ∈ range (n+1), BF n h)
    (hcF : ∀ n, cF n = ∑ h ∈ range (n+1), CF n h)
    (hl : ∀ n h, ∑ k ∈ (range (n+1)).filter (· ≤ h+1),
      r k * max 0 (BF (n-k) h - metricErr L n k * bHeight (n-k) h) ≤ CF n (h+1))
    (hu : ∀ n h, CF n (h+1) ≤ ∑ k ∈ range (n+1),
      r k * (if 2*k ≤ n then BF (n-k) h + metricErr L n k * bHeight (n-k) h
            else bHeight (n-k) h))
    (hmean : Tendsto (fun n => (bF n + cF n) / (b n + c n)) atTop (𝓝 a)) :
    Tendsto (fun n => bF n / b n) atTop (𝓝 a) ∧
    Tendsto (fun n => cF n / c n) atTop (𝓝 a) := by
  obtain ⟨ρ,Cu,h⟩ := existence
  exact weighted_parity ρ Cu r b c bHeight cHeight BF CF threshold bF cF L a hL
    h.positive h.positive_constant r_nonneg r_zero (by simp) (by rw [r_two]; norm_num)
    bHeight_nonneg cHeight_nonneg bHeight_eq_zero cHeight_eq_zero (fun _ => rfl)
    (fun _ => rfl) hBF hCF hBB hCC hbF hcF hl hu h.mass threshold_mono threshold_diverges
    h.bicentral h.central h.short_c h.short_b h.off hmean
end Walsh
