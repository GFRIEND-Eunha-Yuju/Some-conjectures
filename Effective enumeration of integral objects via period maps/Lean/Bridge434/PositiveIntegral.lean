import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

open AlgebraicGeometry CategoryTheory

namespace Positive

theorem integral_of_connected {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [Smooth π] [ConnectedSpace X] : IsIntegral X :=
  π.isIntegral_of_smooth

#print axioms integral_of_connected
end Positive
