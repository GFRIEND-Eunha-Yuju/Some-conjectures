import IntAtAbv
import InertiaPlace
import LocalBase

open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1400

theorem int_at_under {L E : Type} [Field L] [Field E] [NumberField L] [NumberField E]
    [Algebra L E] (v : FinPlace E) (x : L) :
    integralAt (v.asIdeal.under (𝓞 L)) x ↔ v.abv (algebraMap L E x) ≤ 1 := by
  rw [← FinPlace.abv_comap, ← int_at_abv]
  rfl

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (L : IntermediateField K E)
    {A R : Type} [CommRing A] [CommRing R] [Algebra R A] [Algebra R L]

theorem int_extension_iff (p : Ideal (𝓞 K)) (hp : p ≠ ⊥)
    (base : ∀ q : Ideal (𝓞 L), q.IsPrime → q.LiesOver p → ∀ r : R,
      integralAt q (algebraMap R L r))
    (φ : A →ₐ[R] L) (S : List A) (hS : Algebra.adjoin R {z | z ∈ S} = ⊤) :
    (∃ (q : Ideal (𝓞 L)) (_ : q.IsPrime), q.LiesOver p ∧
      q.ramificationIdx (𝓞 K) = 1 ∧
      ∃! ψ : A →+* (localAlgebra (F := L) ℤ q), ∀ z, (ψ z : L) = φ z) ↔
    (∃ v : FinPlace E, v.asIdeal.under (𝓞 K) = p ∧
      (∀ x ∈ S.map (fun z => algebraMap L E (φ z)), v.abv x ≤ 1) ∧
      (v.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1) := by
  have test (v : FinPlace E) :
      (∀ z ∈ S, integralAt (v.asIdeal.under (𝓞 L)) (φ z)) ↔
      ∀ x ∈ S.map (fun z => algebraMap L E (φ z)), v.abv x ≤ 1 := by
    simp only [int_at_under, List.forall_mem_map]
  constructor
  · rintro ⟨q, hq, hqp, he, ht⟩
    obtain ⟨⟨w, hw, hwq⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 E)))
    haveI : w.LiesOver p := Ideal.LiesOver.trans w q p
    let v : FinPlace E := ⟨w, hw, Ideal.ne_bot_of_liesOver_of_ne_bot hp w⟩
    refine ⟨v, (w.over_def p).symm, (test v).mp ?_, ?_⟩
    · change ∀ z ∈ S, integralAt (w.under (𝓞 L)) (φ z)
      rw [← w.over_def q]
      exact (extend_localized_base q φ (base q hq hqp) hS).mpr ht
    · change (w.under (𝓞 L)).ramificationIdx (𝓞 K) = 1
      rwa [← w.over_def q]
  · rintro ⟨v, hv, hx, he⟩
    haveI : v.asIdeal.LiesOver p := ⟨hv.symm⟩
    haveI : (v.asIdeal.under (𝓞 L)).LiesOver p := by
      rw [← hv]
      exact ⟨by rw [Ideal.under_under]⟩
    exact ⟨_, inferInstance, inferInstance, he,
      (extend_localized_base _ φ (base _ inferInstance inferInstance) hS).mp ((test v).mpr hx)⟩

#print axioms int_at_under
#print axioms int_extension_iff

end Q478.External
