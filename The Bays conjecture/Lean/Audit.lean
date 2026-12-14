import Q475Baker

#check Q475.baker_checked
#print axioms Matveev.Baker.baker
#print axioms Q475.baker_checked

example : ∀ (r : ℕ) (β : Fin r → ℂ), LinearIndependent ℚ β →
    (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) →
      LinearIndependent (algebraicClosure ℚ ℂ) β := Q475.baker_checked
