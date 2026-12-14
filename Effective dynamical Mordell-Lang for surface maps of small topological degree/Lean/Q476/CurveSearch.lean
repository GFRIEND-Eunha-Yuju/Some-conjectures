import Q476.AlgoRun
import Q476.CurveDegree
import Q476.CurveDoubling

/-! Section 7. Executable search given exact point equality and height comparison.
The real height and its finiteness property occur only in correctness proofs. -/

namespace Q476.CurveSearch

open Q476.Algo

variable {X : Type*} [DecidableEq X]

/-- At stage k test the k-th pair for a repeat and the k-th candidate cutoff. -/
def accepted (x : ℕ → X) (stop : ℕ → Bool) (k : ℕ) : Bool :=
  decide (0 < (Nat.unpair k).2 ∧
    x (Nat.unpair k).1 = x ((Nat.unpair k).1 + (Nat.unpair k).2)) || stop k

theorem halts (x : ℕ → X) (stop : ℕ → Bool)
    (alternative : (∃ i j, i < j ∧ x i = x j) ∨ ∃ N, stop N = true) :
    ∃ k, accepted x stop k = true := by
  rcases alternative with ⟨i, j, hij, same⟩ | ⟨N, hN⟩
  · refine ⟨Nat.pair i (j - i), ?_⟩
    simp only [accepted, Nat.unpair_pair, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨by omega, by rwa [Nat.add_sub_of_le hij.le]⟩
  · exact ⟨N, by simp [accepted, hN]⟩

def solve (x : ℕ → X) (hit : X → Bool) (stop : ℕ → Bool)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (alternative : (∃ i j, i < j ∧ x i = x j) ∨ ∃ N, stop N = true)
    (safe : ∀ N, stop N = true → ∀ n ≥ N, hit (x n) ≠ true) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (x n) = true} := by
  let k := Nat.find (halts x stop alternative)
  have success : accepted x stop k = true := Nat.find_spec (halts x stop alternative)
  if rep : 0 < (Nat.unpair k).2 ∧
      x (Nat.unpair k).1 = x ((Nat.unpair k).1 + (Nat.unpair k).2) then
    exact ⟨repeatAnswer (fun j => hit (x j)) (Nat.unpair k).1 (Nat.unpair k).2,
      repeatAnswer_correct x step _ _ rep.1 rep.2 hit⟩
  else
    have hstop : stop k = true := by
      simp only [accepted, Bool.or_eq_true, decide_eq_true_eq] at success
      exact success.resolve_left rep
    exact ⟨hitPrefix (fun j => hit (x j)) k,
      hitPrefix_correct_of_avoid (fun j => hit (x j)) k (safe k hstop)⟩

/-- The two variants differ only in how they certify the start of a high tail. -/
def heightSearch (x : ℕ → X) (hit : X → Bool) (stop : ℕ → Bool)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (h : X → ℝ) (T : ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : X | h z ≤ B})
    (bounded : ∀ z, hit z = true → h z ≤ T)
    (eventual : (∃ M, ∀ n ≥ M, T < h (x n)) → ∃ N, stop N = true)
    (sound : ∀ N, stop N = true → ∀ n ≥ N, T < h (x n)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (x n) = true} :=
  solve x hit stop step
    (Or.imp id eventual (CurveDegree.repeat_or_eventually_gt x h northcott T))
    (fun N hN n hn hhit => (not_lt_of_ge (bounded _ hhit)) (sound N hN n hn))

def degreeSearch (x : ℕ → X) (hit : X → Bool) (above : ℕ → Bool)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (h : X → ℝ) (C T : ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : X | h z ≤ B})
    (bounded : ∀ z, hit z = true → h z ≤ T)
    (compareHeight : ∀ n, above n = true ↔ T < h (x n))
    (growth : ∀ n, 3 / 2 * h (x n) - C ≤ h (x (n + 1)))
    (threshold : 2 * C ≤ T) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (x n) = true} := by
  refine heightSearch x hit above step h T northcott bounded ?_ ?_
  · rintro ⟨M, high⟩
    exact ⟨M, (compareHeight M).mpr (high M le_rfl)⟩
  · intro N stop n hn
    exact (CurveDegree.permanent_escape x h C T growth threshold
      ((compareHeight N).mp stop) n hn).1

def doublingSearch (x : ℕ → X) (hit : X → Bool) (above : ℕ → Bool)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (h : X → ℝ) (C T : ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : X | h z ≤ B})
    (bounded : ∀ z, hit z = true → h z ≤ T)
    (compareHeight : ∀ n, above n = true ↔ T < h (x n))
    (growth : ∀ n, 3 / 2 * h (x n) - C ≤ h (x (2 * n)) ∧
      3 / 2 * h (x n) - C ≤ h (x (2 * n + 1)))
    (threshold : 2 * C ≤ T) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (x n) = true} := by
  refine heightSearch x hit (CurveDoubling.block above) step h T northcott bounded ?_ ?_
  · rintro ⟨M, high⟩
    exact CurveDoubling.block_exists above
      ⟨M, fun n hn => (compareHeight n).mpr (high n hn)⟩
  · intro N stop
    obtain ⟨positive, seed⟩ := (CurveDoubling.block_iff above N).mp stop
    exact CurveDoubling.permanent_escape (fun n => h (x n)) C T growth threshold positive
      (fun n hn small => (compareHeight n).mp (seed n hn small))

end Q476.CurveSearch
