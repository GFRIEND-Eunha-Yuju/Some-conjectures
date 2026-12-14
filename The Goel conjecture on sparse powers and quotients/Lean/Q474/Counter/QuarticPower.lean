import Q474.Counter.Powers

/-! The finite test for the power sums of the four roots of X^4 + X + 1. -/

namespace Q474.Counter

/-- Four consecutive terms, computed with one recursive call per step. -/
def quarticState : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (4, 0, 0, -3)
  | n + 1 =>
    let s := quarticState n
    (s.2.1, s.2.2.1, s.2.2.2, -s.2.1 - s.1)

def quarticTerm (n : ℕ) : ℤ := (quarticState n).1

theorem quartic_initial :
    (quarticTerm 0, quarticTerm 1, quarticTerm 2, quarticTerm 3) =
      ((4 : ℤ), (0 : ℤ), (0 : ℤ), (-3 : ℤ)) := rfl

theorem quartic_step (n : ℕ) :
    quarticTerm (n + 4) = -quarticTerm (n + 1) - quarticTerm n := rfl

theorem quartic_unique (u : ℕ → ℤ)
    (h0 : u 0 = 4) (h1 : u 1 = 0) (h2 : u 2 = 0) (h3 : u 3 = -3)
    (step : ∀ n, u (n + 4) = -u (n + 1) - u n) (n : ℕ) :
    quarticTerm n = u n := by
  have hs : quarticState n = (u n, u (n + 1), u (n + 2), u (n + 3)) := by
    induction n with
    | zero => simp [quarticState, h0, h1, h2, h3]
    | succ n ih =>
      rw [quarticState, ih]
      change (u (n + 1), u (n + 2), u (n + 3), -u (n + 1) - u n) =
        (u (n + 1), u (n + 2), u (n + 3), u (n + 4))
      rw [step n]
  exact congrArg Prod.fst hs

def quarticExpected : List ℕ := [0, 1, 2, 5, 8, 12, 19]

theorem quartic_expected_values :
    quarticExpected.map quarticTerm = [4, 0, 0, 0, 4, -1, 0] := by decide

/-- Evaluate `#eval Q474.Counter.quarticCheck` to check all 501 indices. -/
def quarticCheck : Bool :=
  (List.range (500 + 1)).all fun n =>
    decide (isPerfectPower (quarticTerm n) = true ↔ n ∈ quarticExpected)

theorem quarticCheck_iff :
    quarticCheck = true ↔
      ∀ n : ℕ, n ≤ 500 → (IsPerfectPower (quarticTerm n) ↔ n ∈ quarticExpected) := by
  simp only [quarticCheck, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq,
    isPerfectPower_iff]

end Q474.Counter
