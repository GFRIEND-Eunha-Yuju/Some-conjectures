import IntUnder
import IntRamification
import IntPlaceSearch

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1400

theorem can_int_search_over :
    Can (ALL (K : Type) [Field K] [NumberField K]
      (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E] [IsGalois K E]
      (L : IntermediateField K E) (p : Ideal (𝓞 K)) [p.IsMaximal]
      (l : List (𝓞 K)) (_ : Ideal.span {z | z ∈ l} = p),
      getE (l.map (algebraMap (𝓞 K) (𝓞 E))) ⟶ₑ nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d) (_ : (d : 𝓞 K) ∈ p),
      INPUT xs : List E, INPUT n : ℕ,
      ALL (σ : Fin n → Gal(E/K))
        (_ : ∀ g : Gal(E/K), g ∉ L.fixingSubgroup ↔ ∃ i, σ i = g),
      getE (fun i => ⇑(σ i)) ⟶ₑ
      getE (∃ v : FinPlace E, v.asIdeal.under (𝓞 K) = p ∧
        (∀ x ∈ xs, v.abv x ≤ 1) ∧
        (v.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1)) := by
  eff_intro K _ _ E _ _ _ L p _ l hl hm h d hd hdp xs n σ hσ hs
  let good := fun v : FinPlace E => v.asIdeal.under (𝓞 K) = p ∧
        (∀ x ∈ xs, v.abv x ≤ 1) ∧
        (v.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1
  have he : (∃ v, good v) ↔ ∃ v : FinPlace E, (d : 𝓞 E) ∈ v.asIdeal ∧ good v := by
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_, hv⟩
      have hm' : (d : 𝓞 K) ∈ v.asIdeal.under (𝓞 K) := hv.1.symm ▸ hdp
      change algebraMap (𝓞 K) (𝓞 E) (d : 𝓞 K) ∈ v.asIdeal at hm'
      rwa [map_natCast] at hm'
    · exact fun ⟨v, _, hv⟩ => ⟨v, hv⟩
  eff_change getE (∃ v, good v)
  rw [he]
  eff_apply can_int_exists_place E d hd good
  · eff
  · eff
  · eff_intro v hv hw
    unfold good
    rw [int_under_iff p l hl v, int_ramification_iff L v n σ hσ]
    eff_have ha : getE (fun x : E => v.abv x ≤ 1)
    · eff_intro x
      eff_apply can_integral_at_place E d hd v hv x <;> eff
    eff_have hb : getE (fun i : Fin n => ∀ z : 𝓞 E,
        intRingAut ((σ i).restrictScalars ℚ).toAlgHom z - z ∈ v.asIdeal)
    · eff_intro i
      eff_apply can_inertia_at_place E d hd v hv ((σ i).restrictScalars ℚ).toAlgHom
      all_goals first | eff | (eff_change getE (⇑(σ i)); eff_intro x; eff_change getE ((fun j => ⇑(σ j)) i x); eff)
    eff

#print axioms can_int_search_over

end Q478.External

