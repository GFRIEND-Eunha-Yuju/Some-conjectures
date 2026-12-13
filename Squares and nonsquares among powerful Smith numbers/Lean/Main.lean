import Combine
import Examples
import Joint
import FactorSparse
import SquareSparse

namespace Smith

/-- Each of the two requested families has arbitrarily large square roots
after removing the fixed multiplier. -/
theorem powerful_family (D : ℕ) (hD : D = 1 ∨ D = 27) :
    ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2) := by
  have hd : 0 < D := by omega
  obtain ⟨t, ht, hlt, hi⟩ := multipliers
  refine combine D hd t ht ?_ F_sparse ?_
  · exact joint D hD t ht hlt hi (target D t) (fun _ => Nat.mod_lt _ (by decide))
  · intro i
    exact S_sparse (D * t i ^ 2) (Nat.mul_pos hd (pow_pos (ht i).pos 2))

/-- McDaniel's first question in §4 of Powerful k-Smith Numbers (1987). -/
theorem mcdaniel :
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ IsSquare n} ∧
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ ¬ IsSquare n} :=
  families powerful_family

theorem prescribed_forms (D : ℕ) (hd : D = 1 ∨ D = 27) :
    Set.Infinite {n : ℕ | SmithNumber n ∧ ∃ x : ℕ, 0 < x ∧ n = D*x^2} :=
  form_infinite hd (powerful_family D hd)

end Smith

#print axioms Smith.prescribed_forms
#print axioms Smith.examples

#print axioms Smith.mcdaniel

