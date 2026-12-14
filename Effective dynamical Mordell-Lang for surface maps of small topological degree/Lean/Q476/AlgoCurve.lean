import Q476.AlgoSurface
import Q476.CurveReduction

/-! Connect the normalized curve solver to the full residue decomposition. -/

namespace Q476.Algo

universe u v

variable {X : Type u}

/-- Each successful test supplies the projection data and a solver for
finite pullbacks. The whole-curve branch is handled by CurveReduction. -/
structure CurveTests (x : ℕ → X) (hit : X → Bool) where
  length : ℕ
  point : ℕ → Bool
  edge : ℕ → Bool
  curveCheck : ℕ → ℕ → Bool
  data : ∀ i j, 0 < j → curveCheck i j = true → CurveReduction.Data.{u,v} x hit i j

variable {x : ℕ → X} {hit : X → Bool}

def CurveTests.tests (t : CurveTests x hit) : ResidueTests where
  length := t.length
  point := t.point
  edge := t.edge
  curveCheck := t.curveCheck
  curveSolver := CurveReduction.solver x hit t.curveCheck t.data

theorem CurveTests.valid (t : CurveTests x hit)
    (bounds : Nonempty (ResidueBounds x hit t.tests)) :
    Nonempty (ResidueEvidence x hit t.tests) := by
  obtain ⟨h⟩ := bounds
  exact ⟨⟨h, CurveReduction.curveSafe x hit t.curveCheck t.data⟩⟩

/-- The curve hypothesis now asks only for finite pullbacks and the
normalization data, rather than for the answer on the full curve. -/
theorem solveSurface_from_curves [DecidableEq X] (k : ℕ) (x : ℕ → X) (hit : X → Bool)
    (t : ∀ r : Fin k, CurveTests (fun m => x (k*m+r.val)) hit)
    (bounds : ∀ r : Fin k, Nonempty (ResidueBounds (fun m => x (k*m+r.val)) hit (t r).tests))
    (hk : 0 < k) (step : ∀ i j, x i = x j → x (i+1) = x (j+1)) (n : ℕ) :
    Covers (solveSurface k x hit (fun r => (t r).tests)
      (fun r => (t r).valid (bounds r))) n ↔ hit (x n) = true :=
  solveSurface_correct k x hit (fun r => (t r).tests) (fun r => (t r).valid (bounds r))
    hk step n

end Q476.Algo
