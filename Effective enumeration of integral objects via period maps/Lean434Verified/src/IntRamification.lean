import IntPlace
import InertiaCriterion

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1400

variable {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ ℂ} [NumberField E] [Algebra K E] [IsGalois K E]

theorem int_ramification_iff (L : IntermediateField K E)
    (v : FinPlace E) (n : ℕ) (σ : Fin n → Gal(E/K))
    (hσ : ∀ g : Gal(E/K), g ∉ L.fixingSubgroup ↔ ∃ i, σ i = g) :
    (v.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1 ↔
      ∀ i : Fin n, ¬ ∀ z : 𝓞 E,
        intRingAut ((σ i).restrictScalars ℚ).toAlgHom z - z ∈ v.asIdeal := by
  rw [Bridge434.Inertia.under_ramification_one_iff L v.asIdeal v.ne_bot]
  change v.asIdeal.inertia Gal(E/K) ≤ L.fixingSubgroup ↔
    ∀ i : Fin n, σ i ∉ v.asIdeal.inertia Gal(E/K)
  constructor
  · intro h i hi
    exact (hσ (σ i)).mpr ⟨i, rfl⟩ (h hi)
  · intro h g hg
    by_contra hx
    obtain ⟨i, rfl⟩ := (hσ g).mp hx
    exact h i hg

#print axioms int_ramification_iff

end Q478.External
