import WalshAsymptotic
import TreeCountsAux
import TreeDiss
import TreeTallAux
import TallDecay
import Short

namespace Walsh
open Filter Topology Finset

noncomputable def threshold (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

theorem threshold_mono : Monotone threshold := by
  intro a b h
  exact Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num))

theorem threshold_diverges : Tendsto threshold atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (show (0:ℝ)<2/5 by norm_num)).comp tendsto_natCast_atTop_atTop)

theorem r_two : r 2 = 1 := by
  have h := r_rec 1
  norm_num at h
  exact h

theorem tall_estimate
    (hrh : ∀ n h, rHeight n (h+1) ≤ ∑ k ∈ range (n+1), r k * rHeight (n-k) h)
    (hbh : ∀ n h, bHeight n h ≤ ∑ k ∈ range (n+1), rHeight k h * rHeight (n-k) h)
    (ρ Cr : ℝ) (hρ : 0 < ρ) (hCr : 0 < Cr)
    (hs : HasSum (fun k => r k * ρ^k) 1)
    (hrl : Tendsto (fun n => r n * ρ^n * (n:ℝ)^(3/2:ℝ)) atTop (𝓝 Cr)) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) < (n:ℝ)^(3/4:ℝ) →
      bt bHeight m (threshold n) * ρ^m ≤ 1/(n:ℝ)^4 := by
  have htail : ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop,
      d / (k:ℝ)^(3/2:ℝ) ≤ r k * ρ^k := by
    refine ⟨Cr/2, by positivity, ?_⟩
    filter_upwards [hrl.eventually (lt_mem_nhds (half_lt_self hCr)),
      eventually_gt_atTop 0] with k hk hk'
    exact (div_le_iff₀ (by positivity)).mpr hk.le
  filter_upwards [tall_decay r ρ r_nonneg hρ hs htail] with n hn
  intro m hm
  apply hn m hm.le
  intro z hz hz'
  have hle (k : ℕ) : r k * z^k ≤ r k * ρ^k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hz'.le k) (r_nonneg _)
  have hzsum : Summable (fun k => r k * z^k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (r_nonneg _) (pow_nonneg hz.le _))
      hle hs.summable
  have hbound := (hzsum.tsum_le_tsum hle hs.summable).trans hs.tsum_eq.le
  exact treeTallAux r rHeight bHeight (fun _ => rfl) rHeight_nonneg rHeight_eq_zero
    hrh hbh m (threshold n) z hz.le hzsum hbound

theorem short_estimate (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hs : HasSum (fun k => r k * ρ^k) 1) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * ρ^n * rLe n (threshold n)) atTop (𝓝 0) := by
  apply (shortEstimate hρ hρ' hs).congr'
  filter_upwards with n
  unfold threshold
  ring
end Walsh
