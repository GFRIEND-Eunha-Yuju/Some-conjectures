import Q476.AlgoPath

/-! Read the two ends and any intermediate point of one path assignment. -/

namespace Q476.Algo

variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ}

theorem pathFormula_cut (charts : List (Fin d → PolyExpr (Fin d) K)) (m : ℕ)
    (z : Fin (m + 1) × Fin d → K) (hz : DNF.Holds (pathFormula charts m) z)
    (i : Fin (m + 1)) :
    ∃ p q r : NormalPoint K d, (fun j => z (0, j)) = p.val ∧
      (fun j => z (i, j)) = q.val ∧ (fun j => z (Fin.last m, j)) = r.val ∧
      partialIterate (projectiveStep charts) i.val p = some q ∧
      partialIterate (projectiveStep charts) (m - i.val) q = some r := by
  induction m with
  | zero =>
      have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
      rw [hi]
      obtain ⟨p, r, hp, hr, run⟩ := pathFormula_points charts 0 z hz
      exact ⟨p, p, r, hp, hp, hr, rfl, run⟩
  | succ m ih =>
      cases i using Fin.cases
      · obtain ⟨p, r, hp, hr, run⟩ := pathFormula_points charts (m + 1) z hz
        exact ⟨p, p, r, hp, hp, hr, rfl, run⟩
      · rename_i j
        rw [pathFormula, DNF.holds_inter, chartFormula_iff, DNF.holds_rename] at hz
        obtain ⟨⟨p, middle, hp, hmiddle, step⟩, tail⟩ := hz
        obtain ⟨start, q, r, hstart, hq, hr, left, right⟩ :=
          ih (fun s => z (s.1.succ, s.2)) tail j
        have agree : middle = start := Subtype.ext (hmiddle.trans hstart)
        subst start
        refine ⟨p, q, r, hp.symm, hq, hr, ?_, ?_⟩
        · change partialIterate (projectiveStep charts) (j.val + 1) p = some q
          rw [partialIterate, step]
          exact left
        · have lengthEq : m + 1 - j.succ.val = m - j.val := by
            change m + 1 - (j.val + 1) = m - j.val
            omega
          rw [lengthEq]
          exact right

theorem pathFormula_midpoint_points (charts : List (Fin d → PolyExpr (Fin d) K)) (k : ℕ)
    (z : Fin (k + k + 1) × Fin d → K) (hz : DNF.Holds (pathFormula charts (k + k)) z) :
    ∃ p q r : NormalPoint K d, (fun i => z (0, i)) = p.val ∧
      (fun i => z (⟨k, by omega⟩, i)) = q.val ∧
      (fun i => z (Fin.last (k + k), i)) = r.val ∧
      partialIterate (projectiveStep charts) k p = some q ∧
      partialIterate (projectiveStep charts) k q = some r := by
  obtain ⟨p, q, r, hp, hq, hr, left, right⟩ :=
    pathFormula_cut charts (k + k) z hz ⟨k, by omega⟩
  refine ⟨p, q, r, hp, hq, hr, left, ?_⟩
  change partialIterate (projectiveStep charts) (k + k - k) q = some r at right
  rwa [Nat.add_sub_cancel] at right

theorem pathFormula_midpoint (charts : List (Fin d → PolyExpr (Fin d) K)) (k : ℕ)
    (p q r : NormalPoint K d)
    (h : partialIterate (projectiveStep charts) k p = some q)
    (hr : partialIterate (projectiveStep charts) k q = some r) :
    ∃ z : Fin (k + k + 1) × Fin d → K, DNF.Holds (pathFormula charts (k + k)) z ∧
      (fun i => z (0, i)) = p.val ∧ (fun i => z (⟨k, by omega⟩, i)) = q.val ∧
      (fun i => z (Fin.last (k + k), i)) = r.val := by
  have full : partialIterate (projectiveStep charts) (k + k) p = some r := by
    rw [partialIterate_add, h]
    exact hr
  obtain ⟨z, hz, first, last⟩ := (pathFormula_iff charts (k + k) p r).mpr full
  obtain ⟨start, middle, _, hstart, hmiddle, _, left, _⟩ :=
    pathFormula_midpoint_points charts k z hz
  have sameStart : start = p := Subtype.ext (hstart.symm.trans first)
  subst start
  have sameMiddle : middle = q := Option.some.inj (left.symm.trans h)
  subst middle
  exact ⟨z, hz, first, hmiddle, last⟩

end Q476.Algo
