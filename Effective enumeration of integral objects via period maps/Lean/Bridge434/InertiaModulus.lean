import InertiaAffine
import IntImage
import IntAction
import IntAut
import IntInertia

open NumberField
namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ ℂ} [NumberField E] [Algebra K E] [IsGalois K E]

/-- Reduction modulo a single positive rational integer contained in w
detects the inertia action on the full ring of integers. -/
theorem inertia_modulus_iff (w : Ideal (𝓞 E)) (d : ℕ) (hd : (d : 𝓞 E) ∈ w)
    (σ : Gal(E/K)) :
    σ ∈ w.inertia Gal(E/K) ↔
    ∀ z : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)},
      intAction (intRingAut (σ.toAlgHom.restrictScalars ℚ)) d z - z ∈ intImage E d w := by
  constructor
  · intro h z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [intAction_mk, ← map_sub, ← int_mem_image_iff E d w hd]
    exact (Ideal.mem_inertia.mp h) a
  · intro h
    apply Ideal.mem_inertia.mpr
    intro a
    have ha := h (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) a)
    rw [intAction_mk, ← map_sub, ← int_mem_image_iff E d w hd] at ha
    exact ha

/-- A single generating set suffices for both tests. Inertia is tested
on a finite quotient, while pointwise fixation is tested on generators
of the possibly nonnormal intermediate field. -/
theorem inertia_generators_iff (w : Ideal (𝓞 E)) (d : ℕ) (hd : (d : 𝓞 E) ∈ w)
    (L : IntermediateField K E) (S : Set E) (hs : IntermediateField.adjoin K S = L) :
    w.inertia Gal(E/K) ≤ L.fixingSubgroup ↔
      ∀ σ : Gal(E/K), (∀ z : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)},
        intAction (intRingAut (σ.toAlgHom.restrictScalars ℚ)) d z - z ∈ intImage E d w) →
        ∀ x ∈ S, σ x = x := by
  subst L
  constructor
  · intro h σ hσ x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp
      (h ((inertia_modulus_iff w d hd σ).mpr hσ)) x (IntermediateField.subset_adjoin K S hx)
  · intro h
    have hle : IntermediateField.adjoin K S ≤
        IntermediateField.fixedField (w.inertia Gal(E/K)) := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      exact (IntermediateField.mem_fixedField_iff _ x).mpr fun σ hσ =>
        h σ ((inertia_modulus_iff w d hd σ).mp hσ) x hx
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr fun x hx =>
      (IntermediateField.mem_fixedField_iff _ x).mp (hle hx) σ hσ

#print axioms inertia_modulus_iff
#print axioms inertia_generators_iff
end Q478.External

