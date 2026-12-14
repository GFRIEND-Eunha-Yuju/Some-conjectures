import Q476.CurveGenusZero
import Q476.CurveProjectedSolve
import Q476.CurveHeightCompare

/-! A finite-fiber semiconjugacy to an affine map of the projective line.
No splitting-field search is required for the upper triangular matrix. -/

namespace Q476.CurveAffineProjection
open Q476.Algo Q476.CurveMobiusData Q476.CurveGenusZero

variable {K : Type*} [Field K] [DecidableEq K] [NumberField K]

def normalForm (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (code : Kˣ → ℕ)
    (accurate : CurveHeightCompare.Accurate code)
    (form : Form K) (valid : form.Valid) (z : Option K) (targets : Finset (Option K)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ form.step^[n] z ∈ targets} := by
  cases form with
  | identity => exact fixedAnswer (u := id) (z := z) rfl targets
  | translation =>
    cases z with
    | none => exact fixedAnswer CurveLinear.translate_infinity targets
    | some p => exact CurveApplications.unipotent coordinate nonzero p targets
  | scaling a =>
    change a ≠ 0 ∧ a ≠ 1 at valid
    cases z with
    | none => exact fixedAnswer (CurveLinear.scale_infinity a) targets
    | some p =>
      if hp : p = 0 then
        subst p
        exact fixedAnswer (CurveLinear.scale_zero a) targets
      else
        let answer := CurveHeightCompare.solveWithCode code accurate (Units.mk0 p hp)
          (Units.mk0 a valid.1) (targets.biUnion unitFiber)
        refine ⟨answer.val, ?_⟩
        intro n
        refine (answer.property n).trans ?_
        rw [unitsTarget_iff]
        exact Iff.symm (iff_of_eq (congrArg (fun t => t ∈ targets)
          (scaled_orbit (Units.mk0 p hp) (Units.mk0 a valid.1) n)))

def solve {X : Type*} [DecidableEq X] (u : X → X) (Q : X) (targets : Finset X)
    (t : X → Option K) (a b : K) (ha : a ≠ 0)
    (fibers : ∀ z, Set.Finite {P | t P = z})
    (law : ∀ P, t (u P) = (t P).map (fun z => a * z + b))
    (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (code : Kˣ → ℕ) (accurate : CurveHeightCompare.Accurate code) :
    {l : List (ℕ × ℕ) // ∀ n, Covers l n ↔ u^[n] Q ∈ targets} := by
  let M : Matrix (Fin 2) (Fin 2) K := !![a, b; 0, 1]
  have det : M.det ≠ 0 := by simp [M, Matrix.det_fin_two, ha]
  have root : M.charpoly.eval 1 = 0 := by
    simp [M, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    <;> ring
  let D := classify M 1
  have valid : D.Valid M := classify_valid M 1 det root
  have semi (P : X) : t (u P) = evaluate M (t P) := by
    rw [law, evaluate_eq_act]
    simp [M, CurveMobius.act_upper]
  let answer := normalForm coordinate nonzero code accurate D.form valid.2.1
    (D.backward (t Q)) ((targets.image t).image D.backward)
  exact CurveProjectedSolve.solve u Q targets t (evaluate M) fibers semi
    ⟨answer.val, fun n => (answer.property n).trans (valid.hit_iff (t Q) (targets.image t) n).symm⟩

end Q476.CurveAffineProjection
