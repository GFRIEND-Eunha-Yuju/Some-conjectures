import Q476.AlgoChartFormula
import Q476.AlgoOrbit

/-! The variables are precisely the coordinates of the consecutive tuples.
At length zero the unique tuple must still be normalized. -/

namespace Q476.Algo

variable {K : Type*} [Field K] {d : ℕ}

def pathFormula (charts : List (Fin d → PolyExpr (Fin d) K)) :
    (m : ℕ) → DNF (Fin (m + 1) × Fin d) K
  | 0 => ChartFormula.normal (fun i => (0, i))
  | m + 1 =>
      DNF.inter
        (chartFormula (fun i => (0, i)) (fun i => ((0 : Fin (m + 1)).succ, i)) charts)
        (DNF.rename (fun p : Fin (m + 1) × Fin d => (p.1.succ, p.2)) (pathFormula charts m))

variable [DecidableEq K]

theorem pathFormula_points (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (z : Fin (m + 1) × Fin d → K) (hz : DNF.Holds (pathFormula charts m) z) :
    ∃ x y : NormalPoint K d, (fun i => z (0, i)) = x.val ∧
      (fun i => z (Fin.last m, i)) = y.val ∧
      partialIterate (projectiveStep charts) m x = some y := by
  induction m with
  | zero =>
      rw [pathFormula, ChartFormula.normal_iff] at hz
      let x : NormalPoint K d := ⟨fun i => z (0, i), hz⟩
      exact ⟨x, x, rfl, rfl, rfl⟩
  | succ m ih =>
      rw [pathFormula, DNF.holds_inter, chartFormula_iff, DNF.holds_rename] at hz
      obtain ⟨⟨x, middle, hx, hnext, step⟩, tail⟩ := hz
      obtain ⟨start, y, hstart, hy, rest⟩ := ih (fun p => z (p.1.succ, p.2)) tail
      have agree : middle = start := Subtype.ext (hnext.trans hstart)
      subst start
      refine ⟨x, y, hx.symm, hy, ?_⟩
      rw [partialIterate, step]
      exact rest

private theorem pathFormula_of_iterate (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (x y : NormalPoint K d)
    (run : partialIterate (projectiveStep charts) m x = some y) :
    ∃ z : Fin (m + 1) × Fin d → K, DNF.Holds (pathFormula charts m) z ∧
      (fun i => z (0, i)) = x.val ∧ (fun i => z (Fin.last m, i)) = y.val := by
  induction m generalizing x with
  | zero =>
      have eq : x = y := Option.some.inj run
      subst y
      refine ⟨fun p => x.val p.2, ?_, rfl, rfl⟩
      rw [pathFormula, ChartFormula.normal_iff]
      exact x.property
  | succ m ih =>
      rw [partialIterate] at run
      cases step : projectiveStep charts x with
      | none => simp [step] at run
      | some middle =>
          rw [step] at run
          obtain ⟨w, tail, start, finish⟩ := ih middle run
          let z : Fin (m + 2) × Fin d → K := fun p =>
            Fin.cases (motive := fun _ => K) (x.val p.2) (fun i => w (i, p.2)) p.1
          have head : (fun i => z (0, i)) = x.val := by
            funext i
            simp [z]
          have shift (j : Fin (m + 1)) (i : Fin d) : z (j.succ, i) = w (j, i) := by
            simp [z]
          refine ⟨z, ?_, head, ?_⟩
          · rw [pathFormula, DNF.holds_inter, chartFormula_iff, DNF.holds_rename]
            constructor
            · refine ⟨x, middle, head.symm, ?_, step⟩
              exact start.symm.trans (funext fun i => (shift 0 i).symm)
            · have eq : (fun p : Fin (m + 1) × Fin d => z (p.1.succ, p.2)) = w :=
                funext fun p => shift p.1 p.2
              rw [eq]
              exact tail
          · exact (funext fun i => shift (Fin.last m) i).trans finish

theorem pathFormula_iff (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (x y : NormalPoint K d) :
    (∃ z : Fin (m + 1) × Fin d → K, DNF.Holds (pathFormula charts m) z ∧
      (fun i => z (0, i)) = x.val ∧ (fun i => z (Fin.last m, i)) = y.val) ↔
      partialIterate (projectiveStep charts) m x = some y := by
  refine ⟨?_, pathFormula_of_iterate charts m x y⟩
  rintro ⟨z, hz, hx, hy⟩
  obtain ⟨start, finish, firstEq, lastEq, run⟩ := pathFormula_points charts m z hz
  have startEq : start = x := Subtype.ext (firstEq.symm.trans hx)
  have finishEq : finish = y := Subtype.ext (lastEq.symm.trans hy)
  rwa [startEq, finishEq] at run

end Q476.Algo
