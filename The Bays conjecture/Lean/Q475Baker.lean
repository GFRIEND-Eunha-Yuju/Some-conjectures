import Matveev.Baker.Theorem21
import Mathlib.FieldTheory.AlgebraicClosure

namespace Q475

/-- Baker's theorem for the logarithms used in the character argument. -/
theorem baker_checked : ∀ (r : ℕ) (β : Fin r → ℂ), LinearIndependent ℚ β →
    (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) →
      LinearIndependent (algebraicClosure ℚ ℂ) β := by
  intro r β hind hexp
  apply Fintype.linearIndependent_iff.mpr
  intro c hsum j
  have hz : (0 : ℂ) + ∑ i, (c i : ℂ) * β i = 0 := by
    rw [zero_add]
    exact hsum
  have hc := (Matveev.Baker.baker (fun i => Complex.exp (β i)) β hexp
    (fun _ => rfl) hind 0 (fun i => (c i : ℂ)) isAlgebraic_zero
    (fun i => mem_algebraicClosure_iff.mp (c i).property) hz).2
  exact Subtype.ext (congrFun hc j)

end Q475
