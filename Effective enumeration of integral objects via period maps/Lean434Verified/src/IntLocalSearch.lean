import IntPlaceSearch

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1000

/-- Search above a positive integer, testing integrality of all given coordinates
and excluding every specified automorphism from inertia. -/
theorem can_int_local_search :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d), INPUT xs : List E, INPUT n : ℕ,
      ALL σ : Fin n → E →ₐ[ℚ] E, getE (fun i => ⇑(σ i)) ⟶ₑ
      getE (∃ v : FinPlace E, (d : 𝓞 E) ∈ v.asIdeal ∧
        (∀ x ∈ xs, v.abv x ≤ 1) ∧
        ∀ i : Fin n, ¬ ∀ z : 𝓞 E, intRingAut (σ i) z - z ∈ v.asIdeal)) := by
  eff_intro E _ h d hd xs n σ hs
  eff_apply can_int_exists_place E d hd (fun v =>
    (∀ x ∈ xs, v.abv x ≤ 1) ∧
    ∀ i : Fin n, ¬ ∀ z : 𝓞 E, intRingAut (σ i) z - z ∈ v.asIdeal)
  · eff
  · eff
  · eff_intro v hv hw
    eff_have ha : getE (fun x : E => v.abv x ≤ 1)
    · eff_intro x
      eff_apply can_integral_at_place E d hd v hv x <;> eff
    eff_have hb : getE (fun i : Fin n => ∀ z : 𝓞 E, intRingAut (σ i) z - z ∈ v.asIdeal)
    · eff_intro i
      eff_apply can_inertia_at_place E d hd v hv (σ i) <;> eff
    eff

#print axioms can_int_local_search

end Q478.External
