import Q476.CurveGenusZero

/-! Return the normal-form solver's list with a proof for the original orbit. -/

namespace Q476.CurveMobiusSolve

open Q476.Algo Q476.CurveMobiusData

variable {K : Type*} [Field K] [DecidableEq K]

def solve [NumberField K] (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (ltHeight : K → K → Bool)
    (correct : ∀ x y, ltHeight x y = true ↔ Height.logHeight₁ x < Height.logHeight₁ y)
    (M : Matrix (Fin 2) (Fin 2) K) (μ : K) (hM : M.det ≠ 0)
    (root : M.charpoly.eval μ = 0) (z : Option K) (targets : Finset (Option K)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ (evaluate M)^[n] z ∈ targets} := by
  let D := classify M μ
  have h : D.Valid M := classify_valid M μ hM root
  let answer := CurveGenusZero.solve coordinate nonzero ltHeight correct
    D.form h.2.1 (D.backward z) (targets.image D.backward)
  exact ⟨answer.val, fun n => (answer.property n).trans (h.hit_iff z targets n).symm⟩

def solveRat (M : Matrix (Fin 2) (Fin 2) ℚ) (μ : ℚ) (hM : M.det ≠ 0)
    (root : M.charpoly.eval μ = 0) (z : Option ℚ) (targets : Finset (Option ℚ)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ (evaluate M)^[n] z ∈ targets} :=
  solve (AddMonoidHom.id ℚ) one_ne_zero CurveDilation.ratLtHeight
    CurveDilation.ratLtHeight_correct M μ hM root z targets

variable {L : Type*} [Field L] [DecidableEq L]

theorem extend_hit_iff (i : K →+* L) (M : Matrix (Fin 2) (Fin 2) K)
    (z : Option K) (targets : Finset (Option K)) (n : ℕ) :
    (evaluate (M.map i))^[n] (z.map i) ∈ targets.image (Option.map i) ↔
      (evaluate M)^[n] z ∈ targets := by
  rw [evaluate_eq_act, evaluate_eq_act]
  simpa only [Finset.mem_image, Set.mem_image, Finset.mem_coe] using
    CurveMobius.extend_hit_iff i M z (targets : Set (Option K)) n

omit [DecidableEq K] [DecidableEq L] in
theorem det_map_ne_zero (i : K →+* L) (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M.det ≠ 0) : (M.map i).det ≠ 0 := by
  rw [Matrix.det_fin_two] at hM
  rw [Matrix.det_fin_two]
  simp only [Matrix.map_apply, ← map_mul, ← map_sub]
  intro h
  apply hM
  apply i.injective
  rw [map_zero]
  exact h

/-- The eigenvalue can lie in a larger presented number field. All input
points and the final statement remain over the original field. -/
def solveInExtension [NumberField L] (i : K →+* L)
    (coordinate : L →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (ltHeight : L → L → Bool)
    (correct : ∀ x y, ltHeight x y = true ↔ Height.logHeight₁ x < Height.logHeight₁ y)
    (M : Matrix (Fin 2) (Fin 2) K) (μ : L) (hM : M.det ≠ 0)
    (root : (M.map i).charpoly.eval μ = 0) (z : Option K) (targets : Finset (Option K)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ (evaluate M)^[n] z ∈ targets} := by
  let answer := solve coordinate nonzero ltHeight correct (M.map i) μ (det_map_ne_zero i M hM)
    root (z.map i) (targets.image (Option.map i))
  exact ⟨answer.val, fun n => (answer.property n).trans (extend_hit_iff i M z targets n)⟩

end Q476.CurveMobiusSolve
