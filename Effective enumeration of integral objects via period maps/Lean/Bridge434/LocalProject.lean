import LocalEffective
import IntImage

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Bridge434.Inertia
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

theorem int_modulus_le (E : IntermediateField ℚ ℂ) [NumberField E] (d p : ℕ) :
    Ideal.span {((d * p : ℕ) : 𝓞 E)} ≤ Ideal.span {(p : 𝓞 E)} := by
  rw [Ideal.span_le, Set.singleton_subset_iff, Nat.cast_mul]
  change (d : 𝓞 E) * (p : 𝓞 E) ∈ Ideal.span {(p : 𝓞 E)}
  rw [Ideal.mem_span_singleton]
  exact dvd_mul_left _ _

/-- Pulling back the image of w modulo p gives its image modulo dp. -/
theorem int_image_factor_iff (E : IntermediateField ℚ ℂ) [NumberField E]
    (p : ℕ) (w : Ideal (𝓞 E)) (hw : (p : 𝓞 E) ∈ w) (d : ℕ)
    (t : 𝓞 E ⧸ Ideal.span {((d * p : ℕ) : 𝓞 E)}) :
    t ∈ intImage E (d * p) w ↔
      Ideal.Quotient.factor (int_modulus_le E d p) t ∈ intImage E p w := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  have hd : ((d * p : ℕ) : 𝓞 E) ∈ w := by
    rw [Nat.cast_mul]
    exact w.mul_mem_left _ hw
  exact (int_mem_image_iff E (d * p) w hd a).symm.trans (int_mem_image_iff E p w hw a)

theorem can_int_image_factor :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT p : ℕ, ALL (w : Ideal (𝓞 E)) (_ : (p : 𝓞 E) ∈ w),
      getE (fun y => y ∈ intImage E p w) ⟶ₑ INPUT d : ℕ,
      INPUT t : 𝓞 E ⧸ Ideal.span {((d * p : ℕ) : 𝓞 E)},
      getE (t ∈ intImage E (d * p) w)) := by
  eff_intro E _ p w hw hm d t
  rw [int_image_factor_iff E p w hw d t]
  eff

/-- One fixed residue membership test suffices for every coordinate. -/
theorem can_integralAt_project :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ INPUT p : ℕ, ALL (_ : 0 < p) (w : Ideal (𝓞 E))
        (_ : (p : 𝓞 E) ∈ w),
      getE (fun y => y ∈ intImage E p w) ⟶ₑ INPUT x : E, getE (integralAt w x)) := by
  eff_intro E _ h p hp w hw hm x
  eff_apply can_integralAt_multiple E p hp w hw x
  · eff
  · eff
  · eff_intro d _ t
    eff_change getE (t ∈ intImage E (d * p) w)
    eff_apply can_int_image_factor E p w hw d t <;> eff
  · eff

theorem can_integralAt_list :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ INPUT p : ℕ, ALL (_ : 0 < p) (w : Ideal (𝓞 E))
        (_ : (p : 𝓞 E) ∈ w),
      INPUT l : List (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}),
      ALL (_ : ∀ y, y ∈ intImage E p w ↔ y ∈ l),
      INPUT xs : List E, getE (∀ x ∈ xs, integralAt w x)) := by
  eff_intro E _ h p hp w hw l hl xs
  eff_have hm : getE (fun y => y ∈ intImage E p w)
  · eff_apply can_int_image_list E p hp w l hl <;> eff
  eff_have hi : getE (fun x : E => integralAt w x)
  · eff_intro x
    eff_apply can_integralAt_project E p hp w hw x <;> eff
  eff

#print axioms can_integralAt_list
#print axioms int_image_factor_iff
#print axioms can_int_image_factor
#print axioms can_integralAt_project

end Q478.External


