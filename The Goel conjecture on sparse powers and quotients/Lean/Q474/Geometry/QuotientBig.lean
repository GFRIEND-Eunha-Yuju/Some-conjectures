import Q474.Geometry.GenericTransport
import Q474.Geometry.LogBig

/-! Bigness for the field of a projected generic point over K. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  {X : Scheme.{0}} [IsIntegral X] {α κ : Type} [Fintype α] [Fintype κ]
  {n : ℕ} {D : Set X}

set_option maxHeartbeats 1800000 in
/-- The character quotient eliminates every integral Euler direction.
The ambient field F can be larger than the function field of the quotient.
No density assumption on K-points is used. -/
theorem log_big_character_quotient
    (π : X ⟶ Sp K) [IsProper π] [CharZero X.Fn] (h : SNCN π D n)
    (x : α → F) (hx : ∀ i, x i ≠ 0)
    (e : minimalDifferenceLattice (genericEquations K x) ≃ₗ[ℤ] (κ → ℤ))
    (f : κ → X.Raw) (hf : ∀ i, X.RegOn Dᶜ (f i))
    (hunit : ∀ i y, y ∉ D → IsUnit (f i y)) :
    letI := π.spFn.toAlgebra
    ∀ σ : X.Fn →ₐ[K] F,
    (⊤ : IntermediateField K X.Fn).map σ =
      IntermediateField.adjoin K (Set.range (projectedCoordinates e x hx)) →
    (∀ i, σ (X.atGen (f i)) = projectedCoordinates e x hx i) →
    Big (logCanonical π D) := by
  let _ := π.spFn.toAlgebra
  intro σ hrange hcoord
  let y := fun i => X.atGen (f i)
  have hcomp : σ ∘ y = projectedCoordinates e x hx := funext hcoord
  refine log_big_of_noEulerDirection π h f hf hunit ?_ ?_
  · apply IntermediateField.map_injective σ
    change (IntermediateField.adjoin K (Set.range y)).map σ = _
    rw [IntermediateField.adjoin_map, ← Set.range_comp, hcomp, hrange]
  · change NoEulerDirection (genericEquations K y)
    rw [← genericEquations_algHom σ y, hcomp]
    exact projected_generic_no_euler x hx e

end Q474.Geometry
