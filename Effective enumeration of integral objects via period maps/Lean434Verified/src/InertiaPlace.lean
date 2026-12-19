import InertiaCriterion

open NumberField

namespace Bridge434.Inertia

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E]

theorem exists_place_iff (L : IntermediateField K E) (v : Ideal (𝓞 K))
    (hv : v ≠ ⊥) (good : Ideal (𝓞 L) → Prop) :
    (∃ p : Ideal (𝓞 L), p.IsPrime ∧ p.LiesOver v ∧
      p.ramificationIdx (𝓞 K) = 1 ∧ good p) ↔
    (∃ w : Ideal (𝓞 E), w.IsPrime ∧ w.LiesOver v ∧
      w.inertia Gal(E/K) ≤ L.fixingSubgroup ∧ good (w.under (𝓞 L))) := by
  constructor
  · rintro ⟨p, hp, hpv, he, hg⟩
    obtain ⟨⟨w, hw, hwp⟩⟩ := (inferInstance : Nonempty (p.primesOver (𝓞 E)))
    haveI : w.LiesOver v := Ideal.LiesOver.trans w p v
    have hne := Ideal.ne_bot_of_liesOver_of_ne_bot hv w
    refine ⟨w, hw, inferInstance, (ramification_one_iff L v p w hne).mp he, ?_⟩
    rwa [← w.over_def p]
  · rintro ⟨w, hw, hwv, hi, hg⟩
    have hne := Ideal.ne_bot_of_liesOver_of_ne_bot hv w
    exact ⟨w.under (𝓞 L), inferInstance, inferInstance,
      (under_ramification_one_iff L w hne).mpr hi, hg⟩

#print axioms exists_place_iff
end Bridge434.Inertia
