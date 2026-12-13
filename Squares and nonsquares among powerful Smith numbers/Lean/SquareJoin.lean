import SquareWindow
import SquareLimit
import SquareHigh
import Moment

namespace Smith
open Filter Topology Finset

set_option maxHeartbeats 1400000 in
theorem square_join
    (low : ∀ (c R k : ℕ), 0<c → 0<R → R ≤ k → ∀ B : Finset ℕ,
      ((range (10^(10000*k))).filter (fun m => c * (101^k * m)^2 % 10^(10000*k) ∈ B)).card ≤
        2*(10^(10000*k)/2^R) + (100*c*10^R)*B.card)
    (pair : ∀ (c k b d : ℕ), 0<c → b < 10^(4*k) → d < 10^(4*k) → b ≠ d →
      ((range (10^(9996*k))).filter (fun a =>
        c * (101^k * (a+10^(9996*k)*b))^2 / 10^(10000*k) % 10^(4*k) =
        c * (101^k * (a+10^(9996*k)*d))^2 / 10^(10000*k) % 10^(4*k))).card ≤
        (100*c)*10^(9992*k))
    (cs : ∀ (H W C : ℕ) (B : Finset ℕ) (f : ℕ → ℕ),
      (∀ b < W, ∀ d < W, b ≠ d →
        ((range H).filter (fun a => f (a+H*b) = f (a+H*d))).card * W ≤ C * H) →
      ((range (H*W)).filter (fun m => f m ∈ B)).card ^ 2 ≤
        B.card * H * ((C+1) * H * W))
    (c : ℕ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => (((range (10^(10000*k))).filter
      (fun m => S (c * (101^k * m)^2) < 90008*k)).card : ℝ) / ((10:ℝ)^(10000*k))) atTop (𝓝 0) := by
  let N : ℕ → ℕ := fun k => 10^(10000*k)
  let W : ℕ → ℕ := fun k => 10^(4*k)
  let H : ℕ → ℕ := fun k => 10^(9996*k)
  let d : ℕ → ℕ := fun k => Nat.log 10 (c*101^(2*k))
  let x : ℕ → ℕ → ℕ := fun k m => c * (101^k * m)^2
  let L k := (range (N k)).filter fun m => x k m % N k ∈ smallDigits 10000 k
  let M k := (range (N k)).filter fun m => x k m / N k % W k ∈ smallDigits 4 k
  let U k := (range (N k)).filter fun m =>
    x k m / 10^(10000*k+d k) % N k ∈ smallDigits 10000 k
  have hN (k : ℕ) : 0 < N k := by unfold N; positivity
  have hW (k : ℕ) : 0 < W k := by unfold W; positivity
  have hd (k : ℕ) : 4*k ≤ d k := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      (10:ℕ)^(4*k) ≤ 101^(2*k) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide) k
      _ ≤ _ := Nat.le_mul_of_pos_left _ hc
  have hL : Tendsto (fun k => ((L k).card : ℝ) / N k) atTop (𝓝 0) := by
    apply sparse_window _ _ _ N hN hN (smallDigits_limit moment_four 10000) _ rfl
    intro R hR
    exact ⟨100*c*10^R, fun k hk => low c R k hc hR hk _⟩
  have hU : Tendsto (fun k => ((U k).card : ℝ) / N k) atTop (𝓝 0) := by
    apply sparse_window _ _ _ N hN hN (smallDigits_limit moment_four 10000) _ rfl
    intro R hR
    exact ⟨100*c*2^R, fun k hk => high_count c R k hc hR hk (d k)
      (Nat.pow_log_le_self 10 (by positivity)) (Nat.lt_pow_succ_log_self (by decide) _) _⟩
  have hM : Tendsto (fun k => ((M k).card : ℝ) / N k) atTop (𝓝 0) := by
    apply sparse_cs _ _ _ W hW hN (smallDigits_limit moment_four 4) (100*c+1)
    intro k
    have hmul : H k * W k = N k := by
      unfold H W N
      rw [← pow_add, show 9996*k+4*k=10000*k by omega]
    have h := cs (H k) (W k) (100*c) (smallDigits 4 k) (fun m => x k m / N k % W k) (by
      intro b hb e he hbe
      refine (Nat.mul_le_mul_right (W k) (pair c k b e hc hb he hbe)).trans ?_
      unfold W H
      rw [mul_assoc, ← pow_add, show 9992*k+4*k=9996*k by omega])
    rw [hmul] at h
    exact (Nat.mul_le_mul_right (W k) h).trans (by rw [← hmul]; exact le_of_eq (by ring))
  have hlim := (hL.add hM).add hU
  rw [zero_add, zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k => by positivity) ?_
  refine Eventually.of_forall fun k => ?_
  have hsub : ((range (N k)).filter fun m => S (x k m) < 90008*k) ⊆ L k ∪ M k ∪ U k := by
    intro m hm
    obtain ⟨hr, hbad⟩ := mem_filter.mp hm
    by_contra hb
    have hl : 2*S (x k m % N k) + k ≥ 9*(10000*k) := by
      by_contra! h
      exact hb (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr
        ⟨hr, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hN k)), h⟩⟩)))))
    have hm' : 2*S (x k m / N k % W k) + k ≥ 9*(4*k) := by
      by_contra! h
      exact hb (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr
        ⟨hr, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hW k)), h⟩⟩)))))
    have hu : 2*S (x k m / 10^(10000*k+d k) % N k) + k ≥ 9*(10000*k) := by
      by_contra! h
      exact hb (mem_union.mpr (.inr (mem_filter.mpr
        ⟨hr, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hN k)), h⟩⟩)))
    exact (not_lt_of_ge (S_three_windows _ k (d k) (hd k) hl hm' hu)) hbad
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hcast : (N k : ℝ) = 10^(10000*k) := by simp [N]
  rw [← hcast, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard

end Smith

