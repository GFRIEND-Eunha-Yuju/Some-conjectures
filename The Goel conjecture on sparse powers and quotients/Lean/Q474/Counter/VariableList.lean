import Q474.Counter.Powers
import OAI.NumberTheory.Transcendence.Eff.Arithmetic
import OAI.NumberTheory.Transcendence.Eff.ListOps

namespace Q474.Counter
open OAI.NumberTheory.Transcendence.Effective

/-- A bounded test used to certify the computability of the bisection test. -/
private def boundedPower (z : ℤ) : Bool :=
  decide (z.natAbs ≤ 1) ||
    (List.range (z.natAbs + 1)).any fun d =>
      decide (2 ≤ d) && (List.range (z.natAbs + 1)).any fun b =>
        decide (z = (b : ℤ) ^ d ∨ z = (-(b : ℤ)) ^ d)

private theorem boundedPower_eq (z : ℤ) : boundedPower z = isPerfectPower z := by
  apply Bool.eq_iff_iff.mpr
  simp only [boundedPower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, Nat.lt_succ_iff, isPerfectPower_iff]
  constructor
  · rintro (h | ⟨d, _, hd, b, _, hb⟩)
    · exact small_perfectPower z h
    · rcases hb with h | h
      · exact ⟨d, hd, b, h⟩
      · exact ⟨d, hd, -(b : ℤ), h⟩
  · rintro ⟨d, hd, b, h⟩
    by_cases hz : z.natAbs ≤ 1
    · exact Or.inl hz
    obtain ⟨he, _, hb⟩ := power_bounds (Nat.lt_of_not_ge hz) hd h
    refine Or.inr ⟨d, he.trans (Nat.log_le_self 2 _), hd, b.natAbs, hb, ?_⟩
    rcases Int.natAbs_eq_iff.mp (rfl : b.natAbs = b.natAbs) with hp | hn
    · exact Or.inl (h.trans (congrArg (fun x : ℤ => x ^ d) hp))
    · exact Or.inr (h.trans (congrArg (fun x : ℤ => x ^ d) hn))

theorem effective_powerIndices :
    Can (INPUT (u : ℕ → ℤ) (B : ℕ), getE (powerIndices u B)) := by
  eff_intro u B
  unfold powerIndices
  rw [← funext boundedPower_eq]
  unfold boundedPower
  eff

theorem effective_variable_list :
    Can (INPUT (u : ℕ → ℤ) (B : ℕ),
      ALL (_ : ∀ n, B < n → ¬ IsPerfectPower (u n)),
      FIND l : List ℕ, ∀ n, n ∈ l ↔ IsPerfectPower (u n)) := by
  eff_intro u B hB
  eff_use powerIndices u B
  · eff_apply effective_powerIndices u B <;> eff
  exact mem_powerIndices_of_no_later u B hB

end Q474.Counter
