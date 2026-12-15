import InertiaCriterion
import RelativeArrowInertia

open NumberField Bridge434.Inertia

namespace Q478.External

variable {K E : Type} [Field K] [Field E] [Algebra K E] [NumberField K]
  [NumberField E] [IsGalois K E]

/-- It suffices to check inertia on the coordinates, even if the field
they generate is not normal over the base field. -/
theorem unramified_coordinate_field (w : Ideal (𝓞 E)) [w.IsPrime] (hw : w ≠ ⊥)
    (S : Set E) (h : ∀ σ ∈ w.inertia Gal(E/K), ∀ x ∈ S, σ x = x) :
    (w.under (𝓞 (IntermediateField.adjoin K S))).ramificationIdx (𝓞 K) = 1 := by
  apply (under_ramification_one_iff (IntermediateField.adjoin K S) w hw).mpr
  have hle : IntermediateField.adjoin K S ≤
      IntermediateField.fixedField (w.inertia Gal(E/K)) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    exact (IntermediateField.mem_fixedField_iff _ x).mpr fun σ hσ => h σ hσ x hx
  intro σ hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr fun x hx =>
    (IntermediateField.mem_fixedField_iff _ x).mp (hle hx) σ hσ

/-- The two actions on the integral local model and its field agree on
the valuation ring. The residue action is trivial on inertia. -/
theorem unramified_arrow_field {R A D k : Type} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Algebra.FormallyUnramified R A]
    [Algebra.EssFiniteType R A] [CommRing D] [IsDomain D] [Algebra R D]
    [Algebra R E] [Algebra D E] [IsScalarTower R D E] [IsIntegrallyClosedIn D E]
    [CommRing k] [Nontrivial k] (w : Ideal (𝓞 E)) [w.IsPrime] (hw : w ≠ ⊥)
    (φ : A →ₐ[R] E) (r : D →+* k)
    (lift : ∀ σ ∈ w.inertia Gal(E/K), ∃ s : D ≃ₐ[R] D, ∃ t : E ≃ₐ[R] E,
      (∀ d, r (s d) = r d) ∧ (∀ d, t (algebraMap D E d) = algebraMap D E (s d)) ∧
      ∀ x, t x = σ x) :
    (w.under (𝓞 (IntermediateField.adjoin K (Set.range φ)))).ramificationIdx (𝓞 K) = 1 := by
  apply unramified_coordinate_field w hw
  rintro σ hσ _ ⟨a, rfl⟩
  obtain ⟨s, t, hs, ht, he⟩ := lift σ hσ
  rw [← he]
  exact finite_arrow_inertia φ r s t hs ht a

#print axioms unramified_coordinate_field
#print axioms unramified_arrow_field
end Q478.External

