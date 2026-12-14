import Q476.AlgoGlobal
import Q476.GrowthChecks

/-!
Assembly of the entire orbit from finitely many residue searches. The program
takes the exact point, edge and curve tests and a solver on certified periodic
curves. Real heights and geometric evidence appear only in proof arguments.
-/

namespace Q476.Algo

open Q476.Growth

/-- Computation on one residue. The curve routine is called only on its domain. -/
structure ResidueTests where
  length : ℕ
  point : ℕ → Bool
  edge : ℕ → Bool
  curveCheck : ℕ → ℕ → Bool
  curveSolver : ∀ i d, 0 < d → curveCheck i d = true → ∀ r : ℕ, r < d → List (ℕ × ℕ)

variable {X : Type*}

/-- The height and geometric hypotheses for a single subsequence. Take X
to be a set of points over one fixed number field for the Northcott input. -/
structure ResidueBounds (x : ℕ → X) (hit : X → Bool) (tests : ResidueTests) where
  height : X → ℝ
  E : ℕ → Prop
  b : ℝ
  T : ℝ
  M : ℝ
  K : ℝ
  B : ℝ
  C : ℝ
  d : ℕ
  component : Fin d → ℕ → Prop
  hb : 1 ≤ b
  hT : 0 ≤ T
  hM : M ≤ T
  recurrence : ∀ i : ℕ, ¬ E i →
    (4*b+2)*height (x (i+1)) - M ≤ height (x (i+2))+b*height (x i)
  cover : ∀ i : ℕ, E i → ∃ c : Fin d, component c i
  detect : Function.Injective x → ∀ c : Fin d, ∀ j : ℕ, 0 < j →
    {i : ℕ | component c i ∧ component c (i+j)}.Infinite →
    ∃ i : ℕ, tests.curveCheck i j = true
  northcott : ∀ t : ℝ, {p : X | height p ≤ t}.Finite
  hK : 1 ≤ K
  bound : ∀ i : ℕ, height (x (i+1)) ≤ K*(height (x i)+1)
  point_iff : ∀ i, tests.point i = true ↔ ¬ E i ∧ T < height (x i)
  edge_iff : ∀ i, tests.edge i = true ↔ 2*b*height (x i) < height (x (i+1))
  hC : C ≤ T
  hL : 0 < tests.length
  hgap : B+1 ≤ (2*b)^tests.length
  endpoint : ∀ i : ℕ, E (i+tests.length) → height (x (i+tests.length)) ≤ B*height (x i)+C
  inside : ∀ i, hit (x i) = true → E i

/-- Add correctness of the curve branch to the geometric bounds. -/
structure ResidueEvidence (x : ℕ → X) (hit : X → Bool) (tests : ResidueTests)
    extends ResidueBounds x hit tests where
  curveSafe : ∀ i j (hj : 0 < j) (hc : tests.curveCheck i j = true) r (hr : r < j) m,
    Covers (tests.curveSolver i j hj hc r hr) m ↔ hit (x (i+r+j*m)) = true

theorem residue_progress {x : ℕ → X} {hit : X → Bool} {tests : ResidueTests}
    (valid : Nonempty (ResidueEvidence x hit tests)) :
    Function.Injective x → (∀ i j, 0 < j → tests.curveCheck i j ≠ true) →
    ∃ s, checkWindow tests.point tests.edge tests.length s = true := by
  obtain ⟨h⟩ := valid
  exact check_progress (x := x) (height := h.height) (L := tests.length)
    h.hb h.hT h.hM h.recurrence h.cover h.detect h.northcott h.hK h.bound h.point_iff h.edge_iff

def solveResidue [DecidableEq X] (x : ℕ → X) (hit : X → Bool) (tests : ResidueTests)
    (valid : Nonempty (ResidueEvidence x hit tests)) : List (ℕ × ℕ) :=
  solveOrbit x hit tests.curveCheck (checkWindow tests.point tests.edge tests.length)
    (checkedCurveSolver tests.curveCheck tests.curveSolver) (residue_progress valid)

theorem solveResidue_correct [DecidableEq X] (x : ℕ → X) (hit : X → Bool)
    (tests : ResidueTests) (valid : Nonempty (ResidueEvidence x hit tests))
    (step : ∀ i j, x i = x j → x (i+1) = x (j+1)) (n : ℕ) :
    Covers (solveResidue x hit tests valid) n ↔ hit (x n) = true := by
  obtain ⟨h⟩ := valid
  refine solve_with_growth_correct (x := x) (height := h.height) (L := tests.length)
    h.hb h.hT h.hM h.recurrence h.cover h.detect h.northcott h.hK h.bound h.point_iff
    h.edge_iff h.hC h.hL h.hgap h.endpoint hit h.inside step
    (checkedCurveSolver tests.curveCheck tests.curveSolver) ?_ n
  intro i j hj hc r hr m
  rw [checkedCurveSolver_eq tests.curveCheck tests.curveSolver i j hj hc r hr]
  exact h.curveSafe i j hj hc r hr m

def solveSurface [DecidableEq X] (k : ℕ) (x : ℕ → X) (hit : X → Bool)
    (tests : Fin k → ResidueTests)
    (valid : ∀ r : Fin k, Nonempty (ResidueEvidence (fun m => x (k*m+r.val)) hit (tests r))) :
    List (ℕ × ℕ) :=
  solveByResidues k fun r hr =>
    solveResidue (fun m => x (k*m+r)) hit (tests ⟨r, hr⟩) (valid ⟨r, hr⟩)

/-- Given the certified residue inputs, the executable result represents the
entire hitting set of the original orbit. -/
theorem solveSurface_correct [DecidableEq X] (k : ℕ) (x : ℕ → X) (hit : X → Bool)
    (tests : Fin k → ResidueTests)
    (valid : ∀ r : Fin k, Nonempty (ResidueEvidence (fun m => x (k*m+r.val)) hit (tests r)))
    (hk : 0 < k) (step : ∀ i j, x i = x j → x (i+1) = x (j+1)) (n : ℕ) :
    Covers (solveSurface k x hit tests valid) n ↔ hit (x n) = true := by
  unfold solveSurface
  refine solveByResidues_correct k hk (fun j => hit (x j)) _ ?_ n
  intro r hr m
  exact solveResidue_correct (fun j => x (k*j+r)) hit (tests ⟨r, hr⟩) (valid ⟨r, hr⟩)
    (residue_step x step k r) m

end Q476.Algo
