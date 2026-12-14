import Q472.Residual.Compile
import Q472.Lattice.Basic

/-!
An executable specialization for coefficients already expanded in a
rational basis. Both the matched pairs and their coordinates are enumerated
directly. No reader list, coordinate certificate or root bound is an input.
-/

namespace Q472.Residual.Rational

variable {k d : ℕ}

def coordinate (j : Fin d) : (Fin d → ℚ) →+ ℚ where
  toFun v := v j
  map_zero' := rfl
  map_add' _ _ := rfl

def line (s : Lattice.Line) (p q : Fin k → List (Fin d → ℚ)) :
    Decision.Solver.Line :=
  Compile.line (List.ofFn (fun i : Fin k => i)) p q
    (fun _ => List.ofFn (fun j : Fin d => coordinate j)) s.a s.b s.c s.d

theorem accepts_iff (s : Lattice.Line) (p q : Fin k → List (Fin d → ℚ)) (t : ℤ) :
    (line s p q).accepts t ↔ 0 ≤ s.x t ∧ 0 ≤ s.y t ∧
      ∀ i, Vector.eval (p i) (s.x t) = Vector.eval (q i) (s.y t) := by
  unfold line Lattice.Line.x Lattice.Line.y
  apply Compile.accepts_iff
  · intro i
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro i n m
    constructor
    · intro h
      funext j
      exact h (coordinate j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    · intro h f _
      exact congrArg f h

theorem solve_iff (s : Lattice.Line) (p q : Fin k → List (Fin d → ℚ)) :
    (line s p q).solve = true ↔
      ∃ t : ℤ, 0 ≤ s.x t ∧ 0 ≤ s.y t ∧
        ∀ i, Vector.eval (p i) (s.x t) = Vector.eval (q i) (s.y t) := by
  rw [Decision.Solver.Line.solve_iff]
  exact exists_congr (accepts_iff s p q)

end Q472.Residual.Rational
