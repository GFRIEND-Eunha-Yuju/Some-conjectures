import Mathlib

open NumberField

namespace Bridge434

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

/-- In a Galois extension of number fields the inertia group at a finite
prime has order equal to its ramification index over the base field. -/
theorem inertia_card (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (v : Ideal (𝓞 K)) (w : Ideal (𝓞 E))
    [w.IsPrime] [w.LiesOver v] (hw : w ≠ ⊥) :
    Nat.card (w.inertia Gal(E/K)) = w.ramificationIdx (𝓞 K) := by
  haveI : v.IsPrime := Ideal.isPrime_of_liesOver w v
  have hv : v ≠ ⊥ := by
    rw [w.over_def v]
    exact Ideal.under_ne_bot (𝓞 K) hw
  haveI : Finite ((𝓞 K) ⧸ v) := Ring.HasFiniteQuotients.finiteQuotient hv
  haveI : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K E
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) v w).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx v w Gal(E/K))

end Bridge434
