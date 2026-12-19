import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry

namespace Bridge434.Jac

theorem exists_smoothN {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
    (π : X ⟶ Sp k) [Smooth π] : ∃ n, SmoothN π n := by
  obtain ⟨n, hn⟩ := constRdim π
  exact ⟨n, inferInstance, hn⟩

#print axioms exists_smoothN

end Bridge434.Jac
