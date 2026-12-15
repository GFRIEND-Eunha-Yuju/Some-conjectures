import RelativeArrowField

open NumberField

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2800000

/-- Over the ring of integers the action on the arrow coordinates is
the actual Galois action. No choice of lifts of inertia is required. -/
theorem integral_arrow_field {K E A : Type} [Field K] [Field E] [Algebra K E]
    [NumberField K] [NumberField E] [IsGalois K E]
    [CommRing A] [Algebra (𝓞 K) A] [Module.Finite (𝓞 K) A]
    [Algebra.FormallyUnramified (𝓞 K) A]
    (w : Ideal (𝓞 E)) [w.IsPrime] (hw : w ≠ ⊥) (φ : A →ₐ[𝓞 K] E) :
    (w.under (𝓞 (IntermediateField.adjoin K (Set.range φ)))).ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨ψ, hψ, _⟩ := relative_integral_arrow_lift (D := 𝓞 E) φ
  apply unramified_coordinate_field w hw
  rintro σ hσ _ ⟨a, rfl⟩
  have he : RingOfIntegers.mapAlgEquiv σ (ψ a) = ψ a := by
    apply arrow_fixed ψ (Ideal.Quotient.mk w) (RingOfIntegers.mapAlgEquiv σ) _ a
    intro x
    exact Ideal.Quotient.eq.mpr ((Ideal.mem_inertia.mp hσ) x)
  rw [← hψ a]
  exact congrArg (fun z : 𝓞 E => (z : E)) he

#print axioms integral_arrow_field
end Q478.External

