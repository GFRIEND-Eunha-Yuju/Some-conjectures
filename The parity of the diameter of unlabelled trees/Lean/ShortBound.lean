import ShortProof
import ShortDecay
import TreeBase
namespace Walsh
open Filter Topology

theorem shortBound {ρ : ℝ} (hr : 0 < ρ)
    (hs : HasSum (fun n => r n * ρ^n) 1)
    {A ε : ℝ} (ha : 1 ≤ A) (hε : 0 < ε)
    (hd : ∀ (N h : ℕ) (x : ℝ), 0 ≤ x → x ≤ ρ*(1+ε) →
      D N (fun n => rLe n (h+1)) x ≤ S N (fun n => rLe n (h+1)) x *
        (A + D N (fun n => rLe n h) x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ) * (rLe n ⌊(n:ℝ)^(2/5:ℝ)⌋₊ * ρ^n)) atTop (𝓝 0) := by
  apply shortDecay (fun n => rLe n ⌊(n:ℝ)^(2/5:ℝ)⌋₊ * ρ^n)
  · exact fun n => mul_nonneg (rLe_nonneg _ _) (pow_nonneg hr.le _)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(-9/10:ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 9/10)).comp tendsto_natCast_atTop_atTop |>.congr'
      (by filter_upwards with n; simp [neg_div])
  filter_upwards [shortSmall A ha, hlim.eventually (gt_mem_nhds hε)] with n hn hne
  let δ := (n:ℝ)^(-9/10:ℝ)
  let H := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let x := ρ*(1+δ)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ ρ*(1+ε) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (show δ < ε from hne).le) hr.le
  let s := fun h => S (n+1) (fun i => rLe i h) x
  let d := fun h => D (n+1) (fun i => rLe i h) x
  have hs' (h : ℕ) : S (n+1) (fun i => rLe i h) ρ ≤ 1 := by
    refine le_trans ?_ ((hs.summable.sum_le_tsum (Finset.range (n+1)) (fun i _ => mul_nonneg (r_nonneg i) (pow_nonneg hr.le i))).trans_eq hs.tsum_eq)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rLe_le_r i h) (pow_nonneg hr.le i)
  have hs0 : ∀ h, 0 ≤ s h :=
    fun h => Finset.sum_nonneg fun i _ => mul_nonneg (rLe_nonneg i h) (pow_nonneg hx i)
  have hd0 : ∀ h, 0 ≤ d h :=
    fun h => Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rLe_nonneg i h)) (pow_nonneg hx i)
  have hbase : d 0 ≤ s 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = 1 <;> simp [rLe_base, hi]
  have he := shortDControl δ A s d ha hδ hd0 hs0
    (fun h => shortDiff hr hδ (n+1) _ (fun i => rLe_nonneg i h) (hs' h))
    (fun h => hd (n+1) h x hx hx') hbase H hn
  change rLe n H * ρ^n * (1+δ)^n ≤ 2
  rw [mul_assoc, ← mul_pow]
  exact (Finset.single_le_sum (f := fun i => rLe i H * x^i)
    (fun i _ => mul_nonneg (rLe_nonneg _ _) (pow_nonneg hx _))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans he
end Walsh

