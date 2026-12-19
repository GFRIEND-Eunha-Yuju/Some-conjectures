import IntAtUnder

open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1400

theorem int_away_point {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (L : IntermediateField K E)
    (v : FinPlace K) (d : ℕ) (hd : (d : 𝓞 K) ∉ v.asIdeal)
    (xs : List E) (hx : ∀ x ∈ xs, IsIntegral ℤ ((d : E) * x))
    (hr : ∀ w : FinPlace E, (d : 𝓞 E) ∉ w.asIdeal →
      (w.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1) :
    ∃ w : FinPlace E, w.asIdeal.under (𝓞 K) = v.asIdeal ∧
      (∀ x ∈ xs, w.abv x ≤ 1) ∧
      (w.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨⟨q, hq, hqv⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  let w : FinPlace E := ⟨q, hq, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q⟩
  have hw : w.asIdeal.under (𝓞 K) = v.asIdeal := (q.over_def v.asIdeal).symm
  have hdw : (d : 𝓞 E) ∉ w.asIdeal := by
    rw [← hw] at hd
    change algebraMap (𝓞 K) (𝓞 E) (d : 𝓞 K) ∉ w.asIdeal at hd
    rwa [map_natCast] at hd
  refine ⟨w, hw, ?_, hr w hdw⟩
  intro x h
  apply (int_at_abv w x).mp
  refine ⟨(d : 𝓞 E), hdw, ⟨(d : E) * x, hx x h⟩, ?_⟩
  change ((d : 𝓞 E) : E) * x = (d : E) * x
  rw [RingOfIntegers.coe_eq_algebraMap, map_natCast]

#print axioms int_away_point
end Q478.External
