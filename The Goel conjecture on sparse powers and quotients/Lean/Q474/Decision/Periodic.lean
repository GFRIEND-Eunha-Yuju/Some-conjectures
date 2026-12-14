import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter

namespace Q474.Decision

/-- A finite prefix followed by residues in the *original* index. -/
structure PeriodicTable where
  cut : ℕ
  period : ℕ
  early : Finset ℕ
  residues : Finset ℕ

def PeriodicTable.accept (table : PeriodicTable) (n : ℕ) : Bool :=
  if n < table.cut then decide (n ∈ table.early)
  else decide (n % table.period ∈ table.residues)

/-- The table takes exactly one sample per residue, at an index at least
    `cut` when the period is positive. -/
def tabulate (cut period : ℕ) (test : ℕ → Bool) : PeriodicTable where
  cut := cut
  period := period
  early := (Finset.range cut).filter (fun n => test n = true)
  residues := (Finset.range period).filter (fun r => test (r + period * cut) = true)

theorem repeat_period {α : Type*} {f : ℕ → α} {c p : ℕ}
    (step : ∀ n, c ≤ n → f (n + p) = f n)
    {n : ℕ} (hn : c ≤ n) (k : ℕ) : f (n + p * k) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, step _ (Nat.le_trans hn (Nat.le_add_right _ _))]
    exact ih

theorem sample_period {α : Type*} {f : ℕ → α} {c p : ℕ} (hp : 0 < p)
    (step : ∀ n, c ≤ n → f (n + p) = f n)
    {n : ℕ} (hn : c ≤ n) : f (n % p + p * c) = f n := by
  have hpc : c ≤ p * c := by
    simpa using Nat.mul_le_mul_right c hp
  have hs : c ≤ n % p + p * c := Nat.le_trans hpc (Nat.le_add_left _ _)
  calc
    f (n % p + p * c) = f (n % p + p * c + p * (n / p)) :=
      (repeat_period step hs _).symm
    _ = f (n + p * c) := by
      rw [Nat.add_right_comm, Nat.mod_add_div]
    _ = f n := repeat_period step hn _

theorem tabulate_correct {test : ℕ → Bool} {c p : ℕ} (hp : 0 < p)
    (step : ∀ n, c ≤ n → test (n + p) = test n)
    (n : ℕ) : (tabulate c p test).accept n = test n := by
  by_cases hn : n < c
  · simp [PeriodicTable.accept, tabulate, hn]
  · simp [PeriodicTable.accept, tabulate, hn, Nat.mod_lt n hp,
      sample_period hp step (Nat.le_of_not_gt hn)]

theorem PeriodicTable.accept_iff (table : PeriodicTable) (n : ℕ) :
    table.accept n = true ↔
      (n < table.cut ∧ n ∈ table.early) ∨
      (table.cut ≤ n ∧ n % table.period ∈ table.residues) := by
  by_cases h : n < table.cut
  · simp [PeriodicTable.accept, h, Nat.not_le_of_gt h]
  · simp [PeriodicTable.accept, h, Nat.le_of_not_gt h]

end Q474.Decision
