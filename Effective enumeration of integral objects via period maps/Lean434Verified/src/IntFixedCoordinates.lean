import IntFixedAuto
import IntCoordinates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia IntermediateField

namespace Q478.External

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1900
set_option synthInstance.maxHeartbeats 350000

theorem can_int_fixed_coordinates :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)), INPUT s : List (𝓞 K),
      INPUT m : ℕ, ALL (H : Fin (m + 1) → Subgroup Gal(E/K)),
      (INPUT j : Fin (m + 1), ALL g : Gal(E/K), getE (⇑g) ⟶ₑ getE (g ∈ H j)) ⟶ₑ
      ALL (x : ∀ j, List (fixedField (H j))),
      getE (fun j => (x j).map (algebraMap (fixedField (H j)) E)) ⟶ₑ
      getE (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
        ∃ j : Fin (m + 1), ∃ (q : Ideal (𝓞 (fixedField (H j)))) (_ : q.IsPrime),
          q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
          ∀ z ∈ x j, integralAt q z)) := by
  eff_intro K E _ _ _ _ hK hE hi s m H hm x hx
  eff_obtain b hb := can_choose_find (Fin (m + 1)) (fun _ => List E)
    (fun j l => IntermediateField.adjoin K {z | z ∈ l} = fixedField (H j))
  · eff
  · eff_intro j
    eff_apply can_int_fixed_auto K E hi (H j)
    · eff
    · eff
    · eff_intro g hg
      eff_apply hm j g
      eff
      eff
  eff_apply can_int_coordinates K E hi s m (fun j => fixedField (H j)) b hb x
  all_goals eff

#print axioms can_int_fixed_coordinates

end Q478.External

