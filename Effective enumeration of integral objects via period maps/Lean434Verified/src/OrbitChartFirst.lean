import OrbitChartBase
import TwistMinimal

open AlgebraicGeometry CategoryTheory Bridge434.Cech

namespace OrbitChart

variable {W S : Scheme.{0}} {D : Atlas S} {n : ℕ}

theorem unique_first (z : Fin n → (W ⟶ D.U)) (i : Fin n) :
    ∃! j, First (D := D) z j ∧ Rel (D := D) (z j) (z i) := by
  refine unique_minimal (R := fun k j => Rel (D := D) (z j) (z k)) ?_ i
  constructor
  · intro k
    exact rel_refl (D := D) (z k)
  · intro k l h
    exact rel_symm (D := D) h
  · intro k l m h h'
    exact rel_trans (D := D) h' h

theorem first_eq {z : Fin n → (W ⟶ D.U)} {i j : Fin n}
    (hi : First (D := D) z i) (hj : First (D := D) z j)
    (hij : Rel (D := D) (z i) (z j)) : i = j :=
  le_antisymm (hi j (rel_symm (D := D) hij)) (hj i hij)

#print axioms unique_first
#print axioms first_eq
end OrbitChart
