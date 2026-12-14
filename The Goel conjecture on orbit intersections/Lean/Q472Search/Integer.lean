import Q472Search.Config

/-! A computable bound uniform over every length at most the input length. -/

namespace Q472Search

set_option maxHeartbeats 1600000

noncomputable def boundPrefix (n d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k s => s + bound (k, d)) (n + 1)

private theorem boundPrefix_ge {m n d : ℕ} (h : m ≤ n) :
    bound (m, d) ≤ boundPrefix n d := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    change bound (0, d) ≤ 0 + bound (0, d)
    exact Nat.le_add_left _ _
  | succ n ih =>
    change bound (m, d) ≤ boundPrefix n d + bound (n + 1, d)
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · rw [heq]
      exact Nat.le_add_left _ _
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (Nat.le_add_right _ _)

/-- Multiply the sum of the bounds for lengths zero through `n` by the
common integer factor. The individual bounds need not increase with length. -/
noncomputable def envelope (n d D : ℕ) : ℕ :=
  boundPrefix n d * (1 + D + n)

theorem envelope_ge {m n d D : ℕ} (h : m ≤ n) :
    bound (m, d) * (1 + D + n) ≤ envelope n d D :=
  Nat.mul_le_mul_right _ (boundPrefix_ge h)

end Q472Search
