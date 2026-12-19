import IntFixedList

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open IntermediateField

namespace Q478.External

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 300000

theorem can_int_fixed_auto :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)) (H : Subgroup Gal(E/K)),
      (ALL g : Gal(E/K), getE (⇑g) ⟶ₑ getE (g ∈ H)) ⟶ₑ
      FIND l : List E, IntermediateField.adjoin K {x | x ∈ l} = fixedField H) := by
  eff_intro K E _ _ _ _ hK hE hi H hm
  eff_have hι : getE (⇑(algebraMap K E))
  · eff_intro x
    eff_change exactC (algebraMap K E x)
    rw [hi]
    eff
  eff_obtain k hk := can_int_base_generators K
  · eff
  eff_obtain n σ hs (ha) := can_int_aut_enum K E k hk
  · eff
  · eff
  eff_apply can_int_fixed_list K E H n σ hs
  · eff
  · eff
  · eff
  · eff_intro i
    eff_apply hm (σ i)
    eff_change getE ((fun j => ⇑(σ j)) i)
    eff

#print axioms can_int_fixed_auto

end Q478.External

