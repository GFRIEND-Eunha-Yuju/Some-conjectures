import IntPrimeTest
import IntImage
import LocalResidue

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

variable (E : IntermediateField ℚ ℂ) [NumberField E] (d : ℕ)

theorem int_prime_correspondence (hd : 0 < d)
    (P : (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) → Prop) :
    intPrimeTest P ↔ ∃ v : FinPlace E, (d : 𝓞 E) ∈ v.asIdeal ∧
      ∀ x : 𝓞 E, P (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) x) ↔ x ∈ v.asIdeal := by
  constructor
  · intro h
    obtain ⟨I, hi, he⟩ := (intPrimeTest_iff P).mp h
    let w := I.comap (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}))
    have hw : (d : 𝓞 E) ∈ w := by
      change Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) (d : 𝓞 E) ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
      exact I.zero_mem
    have hn : w ≠ ⊥ := by
      intro e
      rw [e, Ideal.mem_bot] at hw
      exact Nat.cast_ne_zero.mpr hd.ne' hw
    have hp : w.IsPrime := Ideal.comap_isPrime _ I
    exact ⟨⟨w, hp, hn⟩, hw, fun x => he _⟩
  · rintro ⟨v, hv, h⟩
    have hp : v.asIdeal.IsPrime := inferInstance
    have hm : (intImage E d v.asIdeal).IsPrime := by
      constructor
      · intro he
        have h1 : (1 : 𝓞 E) ∈ v.asIdeal := by
          rw [int_mem_image_iff E d v.asIdeal hv, he]
          trivial
        exact hp.ne_top (top_unique (by
          intro x _
          simpa using v.asIdeal.mul_mem_left x h1))
      · intro x y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_mul, ← int_mem_image_iff E d v.asIdeal hv,
          ← int_mem_image_iff E d v.asIdeal hv, ← int_mem_image_iff E d v.asIdeal hv]
        exact hp.mem_or_mem
    refine (intPrimeTest_iff P).mpr ⟨_, hm, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (h x).trans (int_mem_image_iff E d v.asIdeal hv x)

#print axioms int_prime_correspondence

end Q478.External

