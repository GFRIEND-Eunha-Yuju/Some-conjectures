import Mathlib

open Filter

namespace Smith

theorem joint_iter (F : ℕ → ℝ → Prop) (base : ∀ k, F k 1)
    (L : ℕ) (hL : 0 < L) (q : ℝ) (hq : 0 < q) (h1 : q < 1)
    (step : ∀ k M, 0 < M → F k M → F (L+k) (q*M))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, ∃ M : ℝ, 0 < M ∧ M < ε ∧ F k M := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  have iterate : ∀ i k : ℕ, F (L * i + k) (q ^ i) := by
    intro i
    induction i with
    | zero => simpa using base
    | succ i ih =>
      intro k
      rw [Nat.mul_succ, pow_succ', Nat.add_comm (L * i) L, Nat.add_assoc]
      exact step _ _ (pow_pos hq i) (ih k)
  filter_upwards [eventually_ge_atTop (L * n)] with k hk
  refine ⟨q ^ n, pow_pos hq n, hn, ?_⟩
  simpa only [Nat.add_sub_of_le hk] using iterate n (k - L * n)

end Smith
