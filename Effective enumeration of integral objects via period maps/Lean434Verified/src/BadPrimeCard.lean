import Mathlib

open scoped NumberField

namespace Q478.External

theorem badPrime_card (E : Type) [Field E] [NumberField E] (d : ℕ) :
    Nat.card (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) = d ^ Module.finrank ℚ E := by
  calc
    _ = Ideal.absNorm (Ideal.span {(d : 𝓞 E)}) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = _ := by rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]

theorem badPrime_finite (E : Type) [Field E] [NumberField E] (d : ℕ) (hd : 0 < d) :
    Finite (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) := by
  apply Nat.finite_of_card_ne_zero
  rw [badPrime_card]
  exact pow_ne_zero _ hd.ne'

#print axioms badPrime_card
#print axioms badPrime_finite

end Q478.External
