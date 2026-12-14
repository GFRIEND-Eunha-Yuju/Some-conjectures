import Q476.CurveProjectedSolve

/-! A list of candidate times suffices if the orbit visits only finitely
many distinct points at these times. The finite set is proof data. -/

namespace Q476.CurveProjectedList

open Q476.Algo

variable {X : Type*}

theorem repeat_of_cover (x : ℕ → X) (projected : List (ℕ × ℕ))
    (fiberBound : ∃ T : Set X, T.Finite ∧ ∀ n, Covers projected n → x n ∈ T)
    (positive : ∃ p ∈ projected, 0 < p.2) :
    ∃ i j : ℕ, i < j ∧ x i = x j := by
  obtain ⟨T, finite, visits⟩ := fiberBound
  obtain ⟨p, member, pos⟩ := positive
  refine CurveProjectedSolve.repeat_of_progression x id (fun y => Set.finite_singleton y)
    finite.toFinset p.1 p.2 pos ?_
  intro k
  exact finite.mem_toFinset.mpr (visits _ ⟨p, member, k, rfl⟩)

/-- Filter singleton candidates directly. A progression of positive
difference gives a terminating search for an actual orbit repetition. -/
def solve [DecidableEq X] (u : X → X) (Q : X) (targets : Finset X)
    (projected : List (ℕ × ℕ))
    (complete : ∀ n, u^[n] Q ∈ targets → Covers projected n)
    (fiberBound : ∃ T : Set X, T.Finite ∧ ∀ n, Covers projected n → u^[n] Q ∈ T) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ u^[n] Q ∈ targets} := by
  have test : (projected.any (fun p => decide (0 < p.2))) = true ↔
      ∃ p ∈ projected, 0 < p.2 := by
    simp only [List.any_eq_true, decide_eq_true_eq]
  if positive : (projected.any (fun p => decide (0 < p.2))) = true then
    have repeated := repeat_of_cover (fun n => u^[n] Q) projected fiberBound (test.mp positive)
    have step (i j : ℕ) (same : u^[i] Q = u^[j] Q) : u^[i + 1] Q = u^[j + 1] Q := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', same]
    let result := CurveSearch.solve (fun n => u^[n] Q)
      (fun z => decide (z ∈ targets)) (fun _ => false) step (Or.inl repeated)
      (by intro N impossible; contradiction)
    exact ⟨result.val, fun n => (result.property n).trans (by simp)⟩
  else
    have singletons (p : ℕ × ℕ) (hp : p ∈ projected) : p.2 = 0 :=
      Nat.eq_zero_of_not_pos (fun pos => positive (test.mpr ⟨p, hp, pos⟩))
    exact ⟨projected.filter (fun p => decide (u^[p.1] Q ∈ targets)),
      CurveProjectedSolve.filter_correct (fun n => u^[n] Q) targets projected singletons complete⟩

end Q476.CurveProjectedList
