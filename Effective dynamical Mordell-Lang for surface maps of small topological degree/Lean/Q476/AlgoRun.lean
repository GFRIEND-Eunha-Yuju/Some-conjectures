import Q476.AlgoOutput
import Q476.AlgoRepeat

/-! Finite answers for a certified cutoff or an observed repeat. -/

namespace Q476.Algo

theorem hitPrefix_correct_of_avoid (hit : ℕ → Bool) (s : ℕ)
    (avoid : ∀ n ≥ s, hit n ≠ true) (n : ℕ) :
    Covers (hitPrefix hit s) n ↔ hit n = true := by
  rw [covers_hitPrefix]
  exact ⟨And.right, fun h => ⟨lt_of_not_ge (fun hn => avoid n hn h), h⟩⟩

/-- Only the prefix and one full period are inspected. -/
def repeatAnswer (hit : ℕ → Bool) (i d : ℕ) : List (ℕ × ℕ) :=
  hitPrefix hit i ++
    (((List.range d).filter fun r => hit (i + r)).map fun r => (i + r, d))

theorem repeatAnswer_correct {α : Type*} (x : ℕ → α)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1)) (i d : ℕ)
    (hd : 0 < d) (hrep : x i = x (i + d)) (hit : α → Bool) (n : ℕ) :
    Covers (repeatAnswer (fun j => hit (x j)) i d) n ↔ hit (x n) = true := by
  refine Iff.trans ?_ (repeat_hit_iff x step i d hd hrep hit n).symm
  rw [repeatAnswer, covers_append, covers_hitPrefix]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p, hp, t, ht⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hr, hh⟩ := List.mem_filter.mp hr
    exact ⟨r, List.mem_range.mp hr, hh, t, ht⟩
  · rintro ⟨r, hr, hh, t, ht⟩
    refine ⟨(i + r, d), List.mem_map.mpr ⟨r, ?_, rfl⟩, t, ht⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hr, hh⟩

/-- The program scans the stages in order without a supplied numerical bound. -/
def firstSuccess {α : Type*} (check : ℕ → Option α)
    (halts : ∃ n, (check n).isSome = true) :
    {a : α // ∃ n, check n = some a} :=
  ⟨(check (Nat.find halts)).get (Nat.find_spec halts),
    Nat.find halts, (Option.some_get (x := check (Nat.find halts)) (Nat.find_spec halts)).symm⟩

end Q476.Algo
