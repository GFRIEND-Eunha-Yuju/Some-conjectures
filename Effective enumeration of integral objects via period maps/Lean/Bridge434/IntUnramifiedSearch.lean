import IntLocalSearch
import IntRamification

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1400

theorem can_int_unramified_search :
    Can (ALL (K : Type) [Field K] [NumberField K]
      (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E] [IsGalois K E]
      (L : IntermediateField K E), nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d), INPUT xs : List E, INPUT n : ℕ,
      ALL (σ : Fin n → Gal(E/K))
        (_ : ∀ g : Gal(E/K), g ∉ L.fixingSubgroup ↔ ∃ i, σ i = g),
      getE (fun i => ⇑(σ i)) ⟶ₑ
      getE (∃ v : FinPlace E, (d : 𝓞 E) ∈ v.asIdeal ∧
        (∀ x ∈ xs, v.abv x ≤ 1) ∧
        (v.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1)) := by
  eff_intro K _ _ E _ _ _ L h d hd xs n σ hσ hs
  simp only [int_ramification_iff L _ n σ hσ]
  eff_apply can_int_local_search E d hd xs n (fun i => ((σ i).restrictScalars ℚ).toAlgHom)
  all_goals first | eff | (eff_change getE (fun i => ⇑(σ i)); eff)

#print axioms can_int_unramified_search

end Q478.External

