import Q476.AlgoRun
import Q476.AlgoResidue
import Q476.AlgoSearch

/-!
The executable discrete part of Section 6. Equality of orbit points is tested
directly. The geometric tests, their soundness, the growth argument excluding
failure of all three searches, and the solver on a periodic curve are inputs.
-/

namespace Q476.Algo

variable {α : Type*}

def checkReturn [DecidableEq α] (x : ℕ → α) (i d : ℕ) : Bool :=
  decide (x i = x (i + d))

/-- Progress is needed only on an injective orbit with no curve certificate. -/
theorem candidate_exists [DecidableEq α] (x : ℕ → α)
    (curveCheck : ℕ → ℕ → Bool) (growthCheck : ℕ → Bool)
    (progress : Function.Injective x → (∀ i d, 0 < d → curveCheck i d ≠ true) →
      ∃ i, growthCheck i = true) :
    ∃ c, ValidCandidate (checkReturn x) curveCheck growthCheck c := by
  by_cases inj : Function.Injective x
  · by_cases curve : ∃ i d, 0 < d ∧ curveCheck i d = true
    · obtain ⟨i, d, hd, hc⟩ := curve
      exact ⟨.curve i d, hd, hc⟩
    · obtain ⟨i, hg⟩ := progress inj fun i d hd hc => curve ⟨i, d, hd, hc⟩
      exact ⟨.growth i, hg⟩
  · obtain ⟨i, d, hd, hr⟩ := exists_repeat_of_not_injective x inj
    exact ⟨.repetition i d, hd, decide_eq_true hr⟩

/-- Search without needing an a priori cutoff for the successful stage. -/
def findCandidate (repeatCheck curveCheck : ℕ → ℕ → Bool)
    (growthCheck : ℕ → Bool)
    (existsCandidate : ∃ c, ValidCandidate repeatCheck curveCheck growthCheck c) :
    {c : SearchCertificate // ValidCandidate repeatCheck curveCheck growthCheck c} := by
  have halts : ∃ n, (stage repeatCheck curveCheck growthCheck n).isSome = true := by
    obtain ⟨n, c, hc⟩ := stage_complete repeatCheck curveCheck growthCheck existsCandidate
    exact ⟨n, Option.isSome_iff_exists.mpr ⟨c, hc⟩⟩
  let result := firstSuccess (stage repeatCheck curveCheck growthCheck) halts
  refine ⟨result.val, ?_⟩
  obtain ⟨n, hn⟩ := result.property
  exact stage_sound repeatCheck curveCheck growthCheck hn

def answer (hit : ℕ → Bool) (curveSolver : ℕ → ℕ → ℕ → List (ℕ × ℕ)) :
    SearchCertificate → List (ℕ × ℕ)
  | .repetition i d => repeatAnswer hit i d
  | .growth i => hitPrefix hit i
  | .curve i d => hitPrefix hit i ++ mergeResidues i d (curveSolver i d)

theorem answer_correct [DecidableEq α] (x : ℕ → α) (hit : α → Bool)
    (curveCheck : ℕ → ℕ → Bool) (growthCheck : ℕ → Bool)
    (curveSolver : ℕ → ℕ → ℕ → List (ℕ × ℕ))
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (growthSafe : ∀ i, growthCheck i = true → ∀ n ≥ i, hit (x n) ≠ true)
    (curveSafe : ∀ i d, 0 < d → curveCheck i d = true →
      ∀ r < d, ∀ m, Covers (curveSolver i d r) m ↔ hit (x (i + r + d * m)) = true)
    (c : SearchCertificate) (valid : ValidCandidate (checkReturn x) curveCheck growthCheck c)
    (n : ℕ) : Covers (answer (fun j => hit (x j)) curveSolver c) n ↔ hit (x n) = true := by
  cases c with
  | repetition i d =>
    change 0 < d ∧ decide (x i = x (i + d)) = true at valid
    exact repeatAnswer_correct x step i d valid.1 (of_decide_eq_true valid.2) hit n
  | growth i =>
    exact hitPrefix_correct_of_avoid (fun j => hit (x j)) i (growthSafe i valid) n
  | curve i d =>
    change 0 < d ∧ curveCheck i d = true at valid
    have tail : Covers (mergeResidues i d (curveSolver i d)) n ↔
        i ≤ n ∧ hit (x n) = true :=
      mergeResidues_correct i d (curveSolver i d) (fun j => hit (x j)) valid.1
        (curveSafe i d valid.1 valid.2) n
    rw [answer, covers_append, covers_hitPrefix, tail]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hn
      exact (lt_or_ge n i).imp (fun h => ⟨h, hn⟩) (fun h => ⟨h, hn⟩)

def solveOrbit [DecidableEq α] (x : ℕ → α) (hit : α → Bool)
    (curveCheck : ℕ → ℕ → Bool) (growthCheck : ℕ → Bool)
    (curveSolver : ℕ → ℕ → ℕ → List (ℕ × ℕ))
    (progress : Function.Injective x → (∀ i d, 0 < d → curveCheck i d ≠ true) →
      ∃ i, growthCheck i = true) : List (ℕ × ℕ) :=
  answer (fun j => hit (x j)) curveSolver
    (findCandidate (checkReturn x) curveCheck growthCheck
      (candidate_exists x curveCheck growthCheck progress)).val

theorem solveOrbit_correct [DecidableEq α] (x : ℕ → α) (hit : α → Bool)
    (curveCheck : ℕ → ℕ → Bool) (growthCheck : ℕ → Bool)
    (curveSolver : ℕ → ℕ → ℕ → List (ℕ × ℕ))
    (progress : Function.Injective x → (∀ i d, 0 < d → curveCheck i d ≠ true) →
      ∃ i, growthCheck i = true)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (growthSafe : ∀ i, growthCheck i = true → ∀ n ≥ i, hit (x n) ≠ true)
    (curveSafe : ∀ i d, 0 < d → curveCheck i d = true →
      ∀ r < d, ∀ m, Covers (curveSolver i d r) m ↔ hit (x (i + r + d * m)) = true)
    (n : ℕ) : Covers (solveOrbit x hit curveCheck growthCheck curveSolver progress) n ↔
      hit (x n) = true :=
  answer_correct x hit curveCheck growthCheck curveSolver step growthSafe curveSafe _
    (findCandidate (checkReturn x) curveCheck growthCheck
      (candidate_exists x curveCheck growthCheck progress)).property n

end Q476.Algo
