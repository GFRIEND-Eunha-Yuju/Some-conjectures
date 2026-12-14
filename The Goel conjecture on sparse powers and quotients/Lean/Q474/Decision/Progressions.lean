import Q474.Decision.Merge

namespace Q474.Decision
namespace PeriodicTable

/-- Only active prefix entries, even if the input table was not normalized. -/
def initialHits (a : PeriodicTable) : Finset ℕ :=
  (Finset.range a.cut).filter (fun n => a.accept n = true)

/-- The first representative of each accepted class after the cutoff. -/
def starts (a : PeriodicTable) : Finset ℕ :=
  (Finset.range (a.cut + a.period)).filter (fun n => a.cut ≤ n ∧ a.accept n = true)

theorem mem_starts (a : PeriodicTable) (n : ℕ) :
    n ∈ a.starts ↔ n < a.cut + a.period ∧ a.cut ≤ n ∧ a.accept n = true := by
  simp [starts]

theorem mem_initialHits (a : PeriodicTable) (n : ℕ) :
    n ∈ a.initialHits ↔ n < a.cut ∧ a.accept n = true := by
  simp [initialHits]

theorem progressions (a : PeriodicTable) (hp : 0 < a.period) (n : ℕ) :
    a.accept n = true ↔ n ∈ a.initialHits ∨
      ∃ r ∈ a.starts, ∃ k : ℕ, n = r + a.period * k := by
  constructor
  · intro h
    rcases Nat.lt_or_ge n a.cut with hn | hn
    · exact Or.inl ((a.mem_initialHits n).mpr ⟨hn, h⟩)
    · have he : n = a.cut + (n - a.cut) % a.period + a.period * ((n - a.cut) / a.period) := by
        rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn]
      have hr : a.cut ≤ a.cut + (n - a.cut) % a.period := Nat.le_add_right _ _
      refine Or.inr ⟨_, (a.mem_starts _).mpr
        ⟨Nat.add_lt_add_left (Nat.mod_lt _ hp) _, hr, ?_⟩, _, he⟩
      exact (repeat_period a.step hr ((n - a.cut) / a.period)).symm.trans
        ((congrArg a.accept he).symm.trans h)
  · rintro (h | ⟨r, hr, k, rfl⟩)
    · exact ((a.mem_initialHits n).mp h).2
    · obtain ⟨_, hrc, hrt⟩ := (a.mem_starts r).mp hr
      exact (repeat_period a.step hrc k).trans hrt

theorem initial_excludes_tail (a : PeriodicTable) {n r : ℕ}
    (hn : n ∈ a.initialHits) (hr : r ∈ a.starts) (k : ℕ) :
    n ≠ r + a.period * k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le ((a.mem_initialHits n).mp hn).1
    (le_trans ((a.mem_starts r).mp hr).2.1 (Nat.le_add_right _ _)))

end PeriodicTable
end Q474.Decision
