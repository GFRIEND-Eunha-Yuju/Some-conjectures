import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Q478.External

variable {R : Type} [CommRing R]

/-- A fraction a/d is integral in the localization at w precisely when
a denominator outside w clears it. When d belongs to w this test uses
only the finite quotient by d in the number field application. -/
theorem residue_clear_iff (w : Ideal R) (a d : R) (hd : d ∈ w) :
    (∃ s : R, s ∉ w ∧ d ∣ s * a) ↔
    ∃ t : R ⧸ Ideal.span {d},
      t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {d})) w ∧
      t * Ideal.Quotient.mk (Ideal.span {d}) a = 0 := by
  let I : Ideal R := Ideal.span {d}
  have hi : I ≤ w := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd)
  have hmem (s : R) : Ideal.Quotient.mk I s ∈ Ideal.map (Ideal.Quotient.mk I) w ↔ s ∈ w := by
    change s ∈ Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) w) ↔ _
    rw [Ideal.comap_map_of_surjective _ (Ideal.Quotient.mk_surjective)]
    change s ∈ w ⊔ RingHom.ker (Ideal.Quotient.mk I) ↔ _
    rw [Ideal.mk_ker,
      sup_eq_left.mpr hi]
  constructor
  · rintro ⟨s, hs, ha⟩
    refine ⟨Ideal.Quotient.mk I s, mt (hmem s).mp hs, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ha
  · rintro ⟨t, ht, ha⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha
    exact ⟨s, mt (hmem s).mpr ht, Ideal.mem_span_singleton.mp ha⟩

#print axioms residue_clear_iff
end Q478.External


