import Mathlib

/-! Section 6. The three finite tests are inputs. Both binary tests take the
actual positive step as their second argument. -/

namespace Q476.Algo

inductive SearchCertificate where
  | repetition (start step : ℕ)
  | growth (start : ℕ)
  | curve (start step : ℕ)
  deriving DecidableEq, Repr

def ValidCandidate (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool) : SearchCertificate → Prop
  | .repetition start step => 0 < step ∧ repeatCheck start step = true
  | .growth start => growthCheck start = true
  | .curve start step => 0 < step ∧ curveCheck start step = true

/-- The sum of start and step stays constant throughout the scan. -/
private def scanPairs (repeatCheck curveCheck : ℕ → ℕ → Bool) :
    ℕ → ℕ → Option SearchCertificate
  | _, 0 => none
  | start, j + 1 =>
      if repeatCheck start (j + 1) = true then some (.repetition start (j + 1))
      else if curveCheck start (j + 1) = true then some (.curve start (j + 1))
      else scanPairs repeatCheck curveCheck (start + 1) j

/-- Stage n checks growth at n and pairs (i,j+1) with i+j=n, stopping at
the first success. There are at most 2n+3 calls to the input tests. -/
def stage (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool) (n : ℕ) : Option SearchCertificate :=
  if growthCheck n = true then some (.growth n)
  else scanPairs repeatCheck curveCheck 0 (n + 1)

private theorem scanPairs_sound (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool) (start remaining : ℕ) {certificate : SearchCertificate}
    (found : scanPairs repeatCheck curveCheck start remaining = some certificate) :
    ValidCandidate repeatCheck curveCheck growthCheck certificate := by
  induction remaining generalizing start with
  | zero => simp [scanPairs] at found
  | succ j ih =>
      rw [scanPairs] at found
      by_cases repeated : repeatCheck start (j + 1) = true
      · rw [if_pos repeated] at found
        rw [← Option.some.inj found]
        exact ⟨Nat.succ_pos _, repeated⟩
      rw [if_neg repeated] at found
      by_cases periodic : curveCheck start (j + 1) = true
      · rw [if_pos periodic] at found
        rw [← Option.some.inj found]
        exact ⟨Nat.succ_pos _, periodic⟩
      rw [if_neg periodic] at found
      exact ih (start + 1) found

theorem stage_sound (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool) {n : ℕ} {certificate : SearchCertificate}
    (found : stage repeatCheck curveCheck growthCheck n = some certificate) :
    ValidCandidate repeatCheck curveCheck growthCheck certificate := by
  rw [stage] at found
  by_cases growing : growthCheck n = true
  · rw [if_pos growing] at found
    rw [← Option.some.inj found]
    exact growing
  rw [if_neg growing] at found
  exact scanPairs_sound repeatCheck curveCheck growthCheck 0 (n + 1) found

private theorem scanPairs_hit (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (i step : ℕ) (positive : 0 < step)
    (hit : repeatCheck i step = true ∨ curveCheck i step = true)
    (start remaining : ℕ) (before : start ≤ i) (total : start + remaining = i + step) :
    ∃ certificate, scanPairs repeatCheck curveCheck start remaining = some certificate := by
  induction remaining generalizing start with
  | zero => omega
  | succ j ih =>
      rw [scanPairs]
      by_cases repeated : repeatCheck start (j + 1) = true
      · rw [if_pos repeated]
        exact ⟨_, rfl⟩
      rw [if_neg repeated]
      by_cases periodic : curveCheck start (j + 1) = true
      · rw [if_pos periodic]
        exact ⟨_, rfl⟩
      rw [if_neg periodic]
      have nextStart : start + 1 ≤ i := by
        by_contra passed
        have sameStart : start = i := by omega
        have sameStep : j + 1 = step := by omega
        rw [sameStart, sameStep] at repeated periodic
        exact hit.elim repeated periodic
      exact ih (start + 1) nextStart (by omega)

theorem stage_growth_hit (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool) (n : ℕ) (hit : growthCheck n = true) :
    stage repeatCheck curveCheck growthCheck n = some (.growth n) := by
  rw [stage, if_pos hit]

/-- Another valid candidate may win at the same stage. -/
theorem stage_pair_hit (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool) (i j : ℕ)
    (hit : repeatCheck i (j + 1) = true ∨ curveCheck i (j + 1) = true) :
    ∃ certificate, stage repeatCheck curveCheck growthCheck (i + j) = some certificate := by
  rw [stage]
  by_cases growing : growthCheck (i + j) = true
  · rw [if_pos growing]
    exact ⟨_, rfl⟩
  rw [if_neg growing]
  exact scanPairs_hit repeatCheck curveCheck i (j + 1) (Nat.succ_pos _) hit
    0 (i + j + 1) (Nat.zero_le _) (by omega)

theorem stage_complete (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool)
    (existsCandidate : ∃ certificate, ValidCandidate repeatCheck curveCheck growthCheck certificate) :
    ∃ n certificate, stage repeatCheck curveCheck growthCheck n = some certificate := by
  obtain ⟨certificate, valid⟩ := existsCandidate
  cases certificate with
  | growth i =>
      exact ⟨i, .growth i, stage_growth_hit repeatCheck curveCheck growthCheck i valid⟩
  | repetition i step =>
      change 0 < step ∧ repeatCheck i step = true at valid
      cases step with
      | zero => exact (Nat.lt_irrefl 0 valid.1).elim
      | succ j =>
          exact ⟨i + j, stage_pair_hit repeatCheck curveCheck growthCheck i j (.inl valid.2)⟩
  | curve i step =>
      change 0 < step ∧ curveCheck i step = true at valid
      cases step with
      | zero => exact (Nat.lt_irrefl 0 valid.1).elim
      | succ j =>
          exact ⟨i + j, stage_pair_hit repeatCheck curveCheck growthCheck i j (.inr valid.2)⟩

example : stage (fun _ _ => true) (fun _ _ => true) (fun _ => true) 0 =
    some (.growth 0) := by rfl

example : stage (fun _ _ => true) (fun _ _ => true) (fun _ => false) 0 =
    some (.repetition 0 1) := by rfl

example : stage (fun _ _ => false) (fun _ step => step == 1) (fun _ => false) 2 =
    some (.curve 2 1) := by rfl

example : stage (fun _ step => step == 0) (fun _ step => step == 0) (fun _ => false) 2 =
    none := by rfl

end Q476.Algo
