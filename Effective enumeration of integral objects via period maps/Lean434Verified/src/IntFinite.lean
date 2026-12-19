import BadPrimeCard
import OAI.NumberTheory.Transcendence.Eff.Quot
import OAI.NumberTheory.Transcendence.Eff.Finite

open OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1800000

/-- Search for an injective tuple of the known full length. -/
theorem can_finData_of_card :
    Can (ALL (R : Type) [ERep R] [Finite R], INPUT n : ℕ,
      ALL (_ : Nat.card R = n), enumerate R ⟶ₑ decEqE R ⟶ₑ finData R) := by
  eff_intro R _ _ n hn _ _
  have e : R ≃ Fin n := (Finite.equivFin R).trans (finCongr hn)
  eff_obtain f hf : FIND f : Fin n → R, Function.Injective f
  · eff_search
    · exact ⟨e.symm, e.symm.injective⟩
    · eff
    · eff
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective (e.injective.comp hf) (e y)
    exact ⟨i, e.injective hi⟩
  eff_split
  · eff
  · eff_apply can_listAll_surj (Fin n) R f hs <;> eff

#print axioms can_finData_of_card

end Q478.External
