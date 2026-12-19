import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Positive

theorem dense_of_finite_image {Y' Y : Scheme.{0}} [IrreducibleSpace Y']
    (b : Y' ⟶ Y) [IsFinite b] (S : Set Y') (h : Dense (b '' S)) : Dense S := by
  have hm : b (genericPoint Y') ∈ b '' closure S :=
    closure_minimal (Set.image_mono subset_closure) (b.isClosedMap _ isClosed_closure)
      (h (b (genericPoint Y')))
  obtain ⟨x,hx,he⟩ := hm
  have hη : genericPoint Y' = x :=
    (b.isDiscrete_preimage_singleton (b (genericPoint Y'))).eq_of_specializes
      ((genericPoint_spec Y').specializes trivial) rfl he
  rw [← hη] at hx
  intro y
  exact ((genericPoint_spec Y').specializes (y := y) trivial).mem_closed isClosed_closure hx

#print axioms dense_of_finite_image
end Positive
