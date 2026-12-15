import OAI.NumberTheory.Vojta.Geometry.Comparison.VolumeGrowth

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry

namespace Q478.External

/-- A nonzero global section gives effectivity in the solver's line model. -/
theorem eff_of_nonzero_section {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp k) [IsProper π]
    (M : X.Line) (s : Γ(Bridge.sheaf M, ⊤)) (hs : s ≠ 0) : Eff M := by
  letI := globalModule π M
  letI : Module.Finite k Γ(Bridge.sheaf M, ⊤) := (volumeSpec π M).finite
  letI : Nontrivial Γ(Bridge.sheaf M, ⊤) := ⟨⟨s, 0, hs⟩⟩
  apply (volumeSpec π M).eff.mpr
  change 0 < Module.finrank k Γ(Bridge.sheaf M, ⊤)
  exact Module.finrank_pos

end Q478.External
