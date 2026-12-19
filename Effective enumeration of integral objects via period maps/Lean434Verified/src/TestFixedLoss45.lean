import TestCurveUpper45

/-! A bounded (not merely sublinear) fixed-part criterion. After a large
but *fixed* twist, the cost of each slice drops by a constant. The finitely
many exceptional slices may depend on that twist. -/
noncomputable section
open Filter
set_option autoImplicit false
namespace Positive.Active.Deng.SatSingular.FixedLoss45

/-- The initial value of each arithmetic progression is allowed to differ. -/
theorem upper_of_step {g : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hs : ∀ᶠ n in atTop, g (n+k) ≤ g n) : ∃ b : ℝ, ∀ n, g n ≤ b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  obtain ⟨b,hb⟩ := ((Set.finite_Iic (N+k)).image g).bddAbove
  refine ⟨b,fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N+k
    · exact hb ⟨n,hn,rfl⟩
    · have h := hN (n-k) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact h.trans (ih (n-k) (by omega))

/-- No uniform threshold in `m` is needed. `d` is the self-intersection,
`a` the intersection with a given curve, and `k` any effective multiple. -/
theorem fixed_loss {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {d a c b : ℝ} {k : ℕ}
    (hk : 0 < k) (ha : 0 < a)
    (low : ∀ n : ℕ, d * (n:ℝ)^2 ≤ 2 * f n + c * ((n:ℝ) + 1))
    (cost : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      g m (n+k) - g m n ≤ (((n+k:ℕ):ℝ)*d - (m:ℝ)*a) * (k:ℝ) + b) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, g m n < f n := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < 2 * a * (k:ℝ) := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 ((d*(k:ℝ)^2 + 2*b + (c+1)*k) / (2*a*k)))
  have gain := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  refine ⟨m, Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (le_max_left _ _) hm),?_⟩
  let q (n : ℕ) := 2 * g m n - d * (n:ℝ)^2 + (c+1) * (n:ℝ)
  have step : ∀ᶠ n in atTop, q (n+k) ≤ q n := by
    filter_upwards [cost m] with n h
    dsimp only [q]
    push_cast at h ⊢
    linarith only [h,gain]
  obtain ⟨B,hB⟩ := upper_of_step hk step
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B+c))] with n hn
  have hu := hB n
  dsimp only [q] at hu
  linarith only [hu,low n,hn]

#print axioms fixed_loss
end Positive.Active.Deng.SatSingular.FixedLoss45
end
