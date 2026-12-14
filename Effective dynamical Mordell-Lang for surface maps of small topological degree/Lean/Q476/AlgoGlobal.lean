import Q476.AlgoSolve

/-! The outer decomposition into the orbits of the k-th iterate. -/

namespace Q476.Algo

/-- A solver is required only on the finitely many valid residues. -/
def solveByResidues (k : ℕ) (solver : ∀ r : ℕ, r < k → List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  mergeResidues 0 k (fun r => if hr : r < k then solver r hr else [])

theorem solveByResidues_correct (k : ℕ) (hk : 0 < k) (hit : ℕ → Bool)
    (solver : ∀ r : ℕ, r < k → List (ℕ × ℕ))
    (correct : ∀ r hr m, Covers (solver r hr) m ↔ hit (k * m + r) = true)
    (n : ℕ) : Covers (solveByResidues k solver) n ↔ hit n = true := by
  refine Iff.trans (mergeResidues_correct 0 k
    (fun r => if hr : r < k then solver r hr else []) hit hk ?_ n)
    (and_iff_right (Nat.zero_le n))
  intro r hr m
  rw [dif_pos hr, Nat.zero_add, Nat.add_comm r (k * m)]
  exact correct r hr m

variable {α : Type*}

/-- Determinism on the original orbit implies determinism on every suborbit. -/
theorem residue_step (x : ℕ → α) (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (k r i j : ℕ) (equal : x (k * i + r) = x (k * j + r)) :
    x (k * (i + 1) + r) = x (k * (j + 1) + r) := by
  rw [Nat.mul_succ, Nat.mul_succ, Nat.add_right_comm (k * i) k r,
    Nat.add_right_comm (k * j) k r]
  exact repeat_shift x step _ _ equal k

/-- A curve procedure with a domain restricted to certified returns can be
used in the unrestricted argument slot of solveOrbit. -/
def checkedCurveSolver (curveCheck : ℕ → ℕ → Bool)
    (solver : ∀ i d, 0 < d → curveCheck i d = true → ∀ r : ℕ, r < d → List (ℕ × ℕ))
    (i d r : ℕ) : List (ℕ × ℕ) :=
  if h : 0 < d ∧ curveCheck i d = true ∧ r < d then
    solver i d h.1 h.2.1 r h.2.2
  else []

theorem checkedCurveSolver_eq (curveCheck : ℕ → ℕ → Bool)
    (solver : ∀ i d, 0 < d → curveCheck i d = true → ∀ r : ℕ, r < d → List (ℕ × ℕ))
    (i d : ℕ) (hd : 0 < d) (hc : curveCheck i d = true) (r : ℕ) (hr : r < d) :
    checkedCurveSolver curveCheck solver i d r = solver i d hd hc r hr := by
  rw [checkedCurveSolver, dif_pos (show 0 < d ∧ curveCheck i d = true ∧ r < d from
    ⟨hd, hc, hr⟩)]

def solveAll [DecidableEq α] (k : ℕ) (x : ℕ → α) (hit : α → Bool)
    (curveCheck : ℕ → ℕ → ℕ → Bool) (growthCheck : ℕ → ℕ → Bool)
    (curveSolver : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ))
    (progress : ∀ r < k, Function.Injective (fun m => x (k * m + r)) →
      (∀ i d, 0 < d → curveCheck r i d ≠ true) → ∃ i, growthCheck r i = true) :
    List (ℕ × ℕ) :=
  solveByResidues k fun r hr =>
    solveOrbit (fun m => x (k * m + r)) hit (curveCheck r) (growthCheck r)
      (curveSolver r) (progress r hr)

theorem solveAll_correct [DecidableEq α] (k : ℕ) (x : ℕ → α) (hit : α → Bool)
    (curveCheck : ℕ → ℕ → ℕ → Bool) (growthCheck : ℕ → ℕ → Bool)
    (curveSolver : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ))
    (progress : ∀ r < k, Function.Injective (fun m => x (k * m + r)) →
      (∀ i d, 0 < d → curveCheck r i d ≠ true) → ∃ i, growthCheck r i = true)
    (hk : 0 < k) (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (growthSafe : ∀ r < k, ∀ i, growthCheck r i = true →
      ∀ n ≥ i, hit (x (k * n + r)) ≠ true)
    (curveSafe : ∀ r < k, ∀ i d, 0 < d → curveCheck r i d = true →
      ∀ l < d, ∀ m, Covers (curveSolver r i d l) m ↔ hit (x (k * (i + l + d * m) + r)) = true)
    (n : ℕ) : Covers (solveAll k x hit curveCheck growthCheck curveSolver progress) n ↔
      hit (x n) = true := by
  unfold solveAll
  refine solveByResidues_correct k hk (fun j => hit (x j)) _ ?_ n
  intro r hr m
  exact solveOrbit_correct (fun j => x (k * j + r)) hit (curveCheck r) (growthCheck r)
    (curveSolver r) (progress r hr) (residue_step x step k r)
    (growthSafe r hr) (curveSafe r hr) m

end Q476.Algo
