import Mathlib

/-!
The natural-number trace sequence for the scalar example in §6.
The addition identity allows passage to any ring by casting.
The identification with the sum of powers of the two roots is separate.
-/

namespace Q472.Examples.Trace

/-- Compute two consecutive terms with one recursive call per step. -/
private def tracePair : ℕ → ℕ × ℕ
  | 0 => (2, 3)
  | m + 1 =>
    let p := tracePair m
    (p.2, 3 * p.2 - p.1)

/-- The sequence with initial values 2 and 3 and characteristic polynomial
    X² - 3X + 1. -/
def traceSeq (m : ℕ) : ℕ := (tracePair m).1

@[simp] theorem trace_zero : traceSeq 0 = 2 := by rfl

@[simp] theorem trace_one : traceSeq 1 = 3 := by rfl

theorem trace_sub (m : ℕ) :
    traceSeq (m + 2) = 3 * traceSeq (m + 1) - traceSeq m := by
  rfl

theorem trace_lt_succ (m : ℕ) : traceSeq m < traceSeq (m + 1) := by
  induction m with
  | zero =>
    change traceSeq 0 < traceSeq 1
    rw [trace_zero, trace_one]
    decide
  | succ m ih =>
    change traceSeq (m + 1) < traceSeq (m + 2)
    rw [trace_sub m]
    omega

theorem trace_strictMono : StrictMono traceSeq :=
  strictMono_nat_of_lt_succ trace_lt_succ

theorem trace_add (m : ℕ) :
    traceSeq (m + 2) + traceSeq m = 3 * traceSeq (m + 1) := by
  rw [trace_sub m]
  have := trace_lt_succ m
  omega

theorem trace_lower (m : ℕ) : m + 2 ≤ traceSeq m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := trace_lt_succ m
    omega

theorem trace_pos (m : ℕ) : 0 < traceSeq m := by
  have := trace_lower m
  omega

theorem trace_unbounded (B : ℕ) : ∃ m, B < traceSeq m := by
  refine ⟨B, ?_⟩
  have := trace_lower B
  omega

end Q472.Examples.Trace
