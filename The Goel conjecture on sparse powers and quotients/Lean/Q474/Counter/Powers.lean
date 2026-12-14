import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Range

/-! Exact finite search for integer perfect powers, with variable exponent (§7). -/

namespace Q474.Counter

def IsPerfectPower (z : ℤ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∃ b : ℤ, z = b ^ d

theorem small_perfectPower (z : ℤ) (hz : z.natAbs ≤ 1) : IsPerfectPower z := by
  have h : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨2, by decide, 0, by decide⟩
  · exact ⟨2, by decide, 1, by decide⟩
  · exact ⟨3, by decide, -1, by decide⟩

/-- Every witness for a nontrivial perfect power lies in the search range. -/
theorem power_bounds {z b : ℤ} {d : ℕ} (hz : 1 < z.natAbs) (hd : 2 ≤ d)
    (h : z = b ^ d) :
    d ≤ Nat.log 2 z.natAbs ∧ (z < 0 → d % 2 = 1) ∧ b.natAbs ≤ z.natAbs := by
  have heq : z.natAbs = b.natAbs ^ d := by rw [h, Int.natAbs_pow]
  have hb : 2 ≤ b.natAbs := by
    by_contra hsmall
    have hle := Nat.pow_le_pow_left (by omega : b.natAbs ≤ 1) d
    rw [Nat.one_pow, ← heq] at hle
    exact Nat.not_le_of_gt hz hle
  refine ⟨Nat.le_log_of_pow_le (by decide) ?_, ?_, ?_⟩
  · rw [heq]
    exact Nat.pow_le_pow_left hb d
  · intro hneg
    by_contra hodd
    have hnonneg : 0 ≤ b ^ d := Int.pow_nonneg_of_even (by omega)
    rw [h] at hneg
    exact (not_lt_of_ge hnonneg) hneg
  · rw [heq]
    exact Nat.le_self_pow (by omega : d ≠ 0) b.natAbs

/-- Bisect a block of `2 ^ fuel` consecutive possible absolute values of the base. -/
def powerAt (z : ℤ) (d : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (z = (lo : ℤ) ^ d ∨ z = (-(lo : ℤ)) ^ d)
  | fuel + 1, lo =>
      if z.natAbs < (lo + 2 ^ fuel) ^ d then powerAt z d fuel lo
      else powerAt z d fuel (lo + 2 ^ fuel)

theorem powerAt_sound (z : ℤ) (d fuel lo : ℕ) (h : powerAt z d fuel lo = true) :
    ∃ b : ℤ, z = b ^ d := by
  induction fuel generalizing lo with
  | zero =>
    simp only [powerAt, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨lo, h⟩
    · exact ⟨-(lo : ℤ), h⟩
  | succ fuel ih =>
    rw [powerAt] at h
    split at h <;> exact ih _ h

theorem powerAt_complete {z b : ℤ} {d : ℕ} (hd : 2 ≤ d) (h : z = b ^ d)
    (fuel lo : ℕ) (hl : lo ≤ b.natAbs) (hu : b.natAbs < lo + 2 ^ fuel) :
    powerAt z d fuel lo = true := by
  induction fuel generalizing lo with
  | zero =>
    rw [Nat.pow_zero] at hu
    have he : b.natAbs = lo := by omega
    simp only [powerAt, decide_eq_true_eq]
    rcases Int.natAbs_eq_iff.mp he with hb | hb
    · exact Or.inl (h.trans (congrArg (fun x : ℤ => x ^ d) hb))
    · exact Or.inr (h.trans (congrArg (fun x : ℤ => x ^ d) hb))
  | succ fuel ih =>
    rw [Nat.pow_succ] at hu
    have he : z.natAbs = b.natAbs ^ d := by rw [h, Int.natAbs_pow]
    rw [powerAt]
    split
    · rename_i hlt
      apply ih lo hl
      rw [he] at hlt
      exact Nat.lt_of_not_ge (fun hge => Nat.not_le_of_gt hlt (Nat.pow_le_pow_left hge d))
    · rename_i hge
      refine ih (lo + 2 ^ fuel) ?_ (by omega)
      rw [he] at hge
      exact Nat.le_of_not_gt (fun hlt => hge (Nat.pow_lt_pow_left hlt (by omega)))

/-- Bound the bisection depth by the bit length of the base. -/
theorem base_bit_bound {z b : ℤ} {d : ℕ} (hd : 2 ≤ d) (h : z = b ^ d) :
    b.natAbs < 2 ^ (Nat.log 2 z.natAbs / d + 1) := by
  apply Nat.lt_of_not_ge
  intro hge
  have hpow := Nat.pow_le_pow_left hge d
  rw [← Nat.pow_mul, ← Int.natAbs_pow, ← h] at hpow
  have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp
    (Nat.lt_succ_self (Nat.log 2 z.natAbs / d))
  exact Nat.not_le_of_gt hlt (Nat.le_log_of_pow_le (by decide) hpow)

/-- The two signs of a base are tested only after checking the exponent. -/
def isPerfectPower (z : ℤ) : Bool :=
  decide (z.natAbs ≤ 1) ||
    (List.range (Nat.log 2 z.natAbs + 1)).any fun d =>
      decide (2 ≤ d ∧ (z < 0 → d % 2 = 1)) &&
        powerAt z d (Nat.log 2 z.natAbs / d + 1) 0

theorem isPerfectPower_iff (z : ℤ) : isPerfectPower z = true ↔ IsPerfectPower z := by
  simp only [isPerfectPower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro (hsmall | ⟨d, _, ⟨hd, _⟩, h⟩)
    · exact small_perfectPower z hsmall
    · exact ⟨d, hd, powerAt_sound z d _ _ h⟩
  · rintro ⟨d, hd, b, h⟩
    by_cases hz : z.natAbs ≤ 1
    · exact Or.inl hz
    obtain ⟨hlog, hodd, _⟩ := power_bounds (Nat.lt_of_not_ge hz) hd h
    refine Or.inr ⟨d, hlog, ⟨hd, hodd⟩, powerAt_complete hd h _ _ (Nat.zero_le _) ?_⟩
    rw [Nat.zero_add]
    exact base_bit_bound hd h

/-- Include the last index N in the finite search. -/
def powerIndices (u : ℕ → ℤ) (N : ℕ) : List ℕ :=
  (List.range (N + 1)).filter fun n => isPerfectPower (u n)

theorem mem_powerIndices (u : ℕ → ℤ) (N n : ℕ) :
    n ∈ powerIndices u N ↔ n ≤ N ∧ IsPerfectPower (u n) := by
  simp only [powerIndices, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    isPerfectPower_iff]

theorem mem_powerIndices_of_no_later (u : ℕ → ℤ) (N : ℕ)
    (h : ∀ n, N < n → ¬ IsPerfectPower (u n)) (n : ℕ) :
    n ∈ powerIndices u N ↔ IsPerfectPower (u n) := by
  rw [mem_powerIndices]
  exact ⟨And.right, fun hp => ⟨Nat.le_of_not_gt (fun hn => h n hn hp), hp⟩⟩

end Q474.Counter
