import Mathlib

/-! Section 7. A finite interval suffices for both doubling maps. -/

namespace Q476.CurveDoubling

theorem binary_tail (P : ℕ → Prop) {N : ℕ} (positive : 0 < N)
    (seed : ∀ n, N ≤ n → n < 2 * N → P n)
    (children : ∀ m, P m → P (2 * m) ∧ P (2 * m + 1)) :
    ∀ n ≥ N, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases small : n < 2 * N
    · exact seed n hn small
    have parent : P (n / 2) := ih (n / 2) (by omega) (by omega)
    rcases children (n / 2) parent with ⟨even, odd⟩
    have parity : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    rcases parity with e | e
    · exact (congrArg P e).mpr even
    · exact (congrArg P e).mpr odd

theorem permanent_escape (h : ℕ → ℝ) (C T : ℝ)
    (step : ∀ n, 3 / 2 * h n - C ≤ h (2 * n) ∧ 3 / 2 * h n - C ≤ h (2 * n + 1))
    (threshold : 2 * C ≤ T) {N : ℕ} (positive : 0 < N)
    (seed : ∀ n, N ≤ n → n < 2 * N → T < h n) :
    ∀ n ≥ N, T < h n := by
  refine binary_tail (fun n => T < h n) positive seed ?_
  intro m hm
  have gain : T < 3 / 2 * h m - C := by linarith
  exact ⟨gain.trans_le (step m).1, gain.trans_le (step m).2⟩

theorem hits_before_escape {X : Type*} [DecidableEq X]
    (x : ℕ → X) (h : X → ℝ) (C T : ℝ) (target : Finset X)
    (step : ∀ n, 3 / 2 * h (x n) - C ≤ h (x (2 * n)) ∧
      3 / 2 * h (x n) - C ≤ h (x (2 * n + 1)))
    (threshold : 2 * C ≤ T) (bounded : ∀ z ∈ target, h z ≤ T)
    {N : ℕ} (positive : 0 < N)
    (seed : ∀ n, N ≤ n → n < 2 * N → T < h (x n)) :
    ∀ n, x n ∈ target ↔ n ∈ (Finset.range N).filter (fun m => x m ∈ target) := by
  intro n
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun hit => ⟨?_, hit⟩, And.right⟩
  by_contra! hn
  exact (not_lt_of_ge (bounded (x n) hit))
    (permanent_escape (fun m => h (x m)) C T step threshold positive seed n hn)

/-- A decidable test using only comparisons on a finite interval. -/
def block (above : ℕ → Bool) (N : ℕ) : Bool :=
  decide (0 < N) && (List.range N).all (fun i => above (N + i))

theorem block_iff (above : ℕ → Bool) (N : ℕ) :
    block above N = true ↔
      0 < N ∧ ∀ n, N ≤ n → n < 2 * N → above n = true := by
  simp only [block, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨positive, test⟩
    refine ⟨positive, ?_⟩
    intro n hn small
    have accepted := test (n - N) (by omega)
    rwa [Nat.add_sub_of_le hn] at accepted
  · rintro ⟨positive, test⟩
    exact ⟨positive, fun i hi => test (N + i) (by omega) (by omega)⟩

theorem block_exists (above : ℕ → Bool)
    (eventual : ∃ M, ∀ n ≥ M, above n = true) :
    ∃ N, block above N = true := by
  obtain ⟨M, hM⟩ := eventual
  exact ⟨M + 1, (block_iff above (M + 1)).2
    ⟨Nat.succ_pos _, fun n hn _ => hM n (by omega)⟩⟩

end Q476.CurveDoubling
