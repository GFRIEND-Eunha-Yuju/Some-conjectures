import OAI.NumberTheory.Vojta.FixedRank.Comparison

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace Q478.External

variable {X : Scheme.{0}}

theorem isLine_of_represents {K : X.Line} {M : X.Modules}
    (rep : Comparison.Represents K M) : IsLine M :=
  rep.line

/-- With empty boundary, the canonical line represents the precise module
used in the solver's height presentation. -/
theorem represents_empty_fixed {k : Type} [Field k] [CharZero k] [IsIntegral X]
    (π : X ⟶ sp k) [IsProper π] [Smooth π] :
    Comparison.Represents (Geometry.canonical π)
      (FixedRank.logCanonicalBundle π (vanishing (X := X) ∅)) :=
  (FixedRank.logFacts π).empty_log _ FixedRank.canonical

#print axioms represents_empty_fixed

end Q478.External
