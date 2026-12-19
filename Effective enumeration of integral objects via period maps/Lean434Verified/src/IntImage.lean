import IntEnum

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

noncomputable def intImage (E : IntermediateField ℚ ℂ) [NumberField E]
    (d : ℕ) (w : Ideal (𝓞 E)) : Ideal (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) :=
  w.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}))

theorem int_mem_image_iff (E : IntermediateField ℚ ℂ) [NumberField E]
    (d : ℕ) (w : Ideal (𝓞 E)) (hd : (d : 𝓞 E) ∈ w) (x : 𝓞 E) :
    x ∈ w ↔ Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) x ∈ intImage E d w := by
  unfold intImage
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have hle : Ideal.span {(d : 𝓞 E)} ≤ w :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd)
    have hsub : y - x ∈ w := hle (Ideal.Quotient.eq.mp he)
    simpa using w.sub_mem hy hsub

theorem can_int_mem_image :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT d : ℕ, ALL (w : Ideal (𝓞 E)) (_ : (d : 𝓞 E) ∈ w),
      getE (fun y => y ∈ intImage E d w) ⟶ₑ INPUT x : 𝓞 E, getE (x ∈ w)) := by
  eff_intro E _ d w hd h x
  rw [int_mem_image_iff E d w hd x]
  eff

theorem can_int_image_list :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT d : ℕ, ALL (_ : 0 < d) (w : Ideal (𝓞 E)),
      INPUT l : List (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}),
      ALL (_ : ∀ y, y ∈ intImage E d w ↔ y ∈ l),
      getE (fun y => y ∈ intImage E d w)) := by
  eff_intro E _ d hd w l hl
  eff_have he : decEqE (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})
  · eff_apply can_intRing_quot_decEq E d hd <;> eff
  eff_intro y
  rw [hl y]
  eff

#print axioms int_mem_image_iff
#print axioms can_int_mem_image
#print axioms can_int_image_list

end Q478.External
