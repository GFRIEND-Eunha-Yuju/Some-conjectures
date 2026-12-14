import Q476.CurveSearch

/-! Pull back a hitting-time algorithm through a finite-fibre semiconjugacy.
The algorithm never has to compute or enumerate a fibre. -/

namespace Q476.CurveProjectedSolve

open Q476.Algo

variable {X Y : Type*}

/-- An injective sequence cannot visit a finite union of finite fibres at
every term of a progression of positive difference. -/
theorem repeat_of_progression (x : ℕ → X) (t : X → Y)
    (fibers : ∀ y, Set.Finite {z | t z = y}) (targets : Finset Y)
    (start step : ℕ) (positive : 0 < step)
    (visits : ∀ k : ℕ, t (x (start + step * k)) ∈ targets) :
    ∃ i j : ℕ, i < j ∧ x i = x j := by
  by_contra h
  have inj : Function.Injective x := by
    intro i j same
    rcases lt_trichotomy i j with earlier | equal | later
    · exact (h ⟨i, j, earlier, same⟩).elim
    · exact equal
    · exact (h ⟨j, i, later, same.symm⟩).elim
  have small : Set.Finite (⋃ y ∈ (targets : Set Y), {z | t z = y}) :=
    targets.finite_toSet.biUnion (fun y _ => fibers y)
  obtain ⟨last, upper⟩ := (small.preimage inj.injOn).bddAbove
  have bound : start + step * (last + 1) ≤ last := by
    apply upper
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨visits (last + 1), rfl⟩⟩
  have growth : 1 * (last + 1) ≤ step * (last + 1) :=
    Nat.mul_le_mul_right (last + 1) positive
  omega

variable [DecidableEq X]

/-- Check only first terms when the list consists of singletons. Distinct
points of the original orbit may share the same projected value. -/
theorem filter_correct (x : ℕ → X) (targets : Finset X) (a : List (ℕ × ℕ))
    (singletons : ∀ p ∈ a, p.2 = 0)
    (complete : ∀ n, x n ∈ targets → Covers a n) (n : ℕ) :
    Covers (a.filter (fun p => decide (x p.1 ∈ targets))) n ↔ x n ∈ targets := by
  constructor
  · rintro ⟨p, hp, k, eq⟩
    obtain ⟨member, hit⟩ := List.mem_filter.mp hp
    have first : n = p.1 := by simpa only [singletons p member, zero_mul, add_zero] using eq
    rw [first]
    exact of_decide_eq_true hit
  · intro hit
    obtain ⟨p, hp, k, eq⟩ := complete n hit
    have first : n = p.1 := by simpa only [singletons p hp, zero_mul, add_zero] using eq
    refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, k, eq⟩
    rw [decide_eq_true_eq, ← first]
    exact hit

/-- A positive step in the projected answer guarantees a repeated point
upstairs. Search for that repetition even if no actual target point is hit. -/
def solve [DecidableEq Y] (u : X → X) (Q : X) (targets : Finset X)
    (t : X → Y) (M : Y → Y) (fibers : ∀ y, Set.Finite {x | t x = y})
    (semiconj : ∀ x, t (u x) = M (t x))
    (answer : {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ M^[n] (t Q) ∈ targets.image t}) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ u^[n] Q ∈ targets} := by
  have projected (n : ℕ) : t (u^[n] Q) = M^[n] (t Q) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', semiconj, ih]
  have test : (answer.val.any (fun p => decide (0 < p.2))) = true ↔
      ∃ p ∈ answer.val, 0 < p.2 := by
    simp only [List.any_eq_true, decide_eq_true_eq]
  if positive : (answer.val.any (fun p => decide (0 < p.2))) = true then
    have repeated : ∃ i j : ℕ, i < j ∧ u^[i] Q = u^[j] Q := by
      obtain ⟨p, member, pos⟩ := test.mp positive
      refine repeat_of_progression (fun n => u^[n] Q) t fibers (targets.image t)
        p.1 p.2 pos ?_
      intro k
      rw [projected]
      exact (answer.property _).mp ⟨p, member, k, rfl⟩
    have step (i j : ℕ) (same : u^[i] Q = u^[j] Q) : u^[i + 1] Q = u^[j + 1] Q := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', same]
    let result := CurveSearch.solve (fun n => u^[n] Q)
      (fun z => decide (z ∈ targets)) (fun _ => false) step (Or.inl repeated)
      (by intro N impossible; contradiction)
    exact ⟨result.val, fun n => (result.property n).trans (by simp)⟩
  else
    have singletons (p : ℕ × ℕ) (hp : p ∈ answer.val) : p.2 = 0 :=
      Nat.eq_zero_of_not_pos (fun pos => positive (test.mpr ⟨p, hp, pos⟩))
    have complete (n : ℕ) (hit : u^[n] Q ∈ targets) : Covers answer.val n := by
      rw [answer.property, ← projected]
      exact Finset.mem_image_of_mem t hit
    exact ⟨answer.val.filter (fun p => decide (u^[p.1] Q ∈ targets)),
      filter_correct (fun n => u^[n] Q) targets answer.val singletons complete⟩

end Q476.CurveProjectedSolve
