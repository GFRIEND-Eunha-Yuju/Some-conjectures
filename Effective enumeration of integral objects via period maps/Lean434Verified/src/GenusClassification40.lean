import GenusMap40
import GenusDegree40

/-! Geometric genus zero characterizes the complex projective line in the
    direction needed by the period argument. -/
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.CurvePeriod

theorem genus_zero_iso (Y : SchFT ℂ) [AlgebraicGeometry.IsIntegral Y.X]
    [Smooth Y.π] [IsProjective Y.π] (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) : Nonempty (Y ≅ projectiveLine) := by
  obtain ⟨f,hs,hdeg⟩ := degree_one_of_genus_zero Y dim hz
  exact GenusDegree40.nonempty_iso_of_degree_one dim f hdeg

end Positive.Active.CurvePeriod
