import CechAway
import Mathlib.NumberTheory.NumberField.Basic

open NumberField

namespace Bridge434.Cech
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1400

variable (K : Type u) {L : Type u} [Field K] [Field L]
  [NumberField K] [NumberField L] [Algebra K L]

theorem subalgebra_fraction (B : Subalgebra (𝓞 L) L) :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors (𝓞 K))) L := by
  letI : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 L) (nonZeroDivisors (𝓞 K))) L :=
    IsIntegralClosure.isLocalization (𝓞 K) K L (𝓞 L)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    exact IsLocalization.map_units L
      (⟨algebraMap (𝓞 K) (𝓞 L) m, m, hm, rfl⟩ :
        Algebra.algebraMapSubmonoid (𝓞 L) (nonZeroDivisors (𝓞 K)))
  · intro z
    obtain ⟨⟨x, _, m, hm, rfl⟩, hx⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid (𝓞 L) (nonZeroDivisors (𝓞 K))) z
    exact ⟨(algebraMap (𝓞 L) B x, ⟨algebraMap (𝓞 K) B m, m, hm, rfl⟩), hx⟩
  · intro x y h
    have e : x = y := Subtype.ext h
    exact ⟨1, by rw [e]⟩

theorem away_fraction (s : 𝓞 L) :
    IsLocalization (Algebra.algebraMapSubmonoid (away (𝓞 L) L s)
      (nonZeroDivisors (𝓞 K))) L :=
  subalgebra_fraction K (away (𝓞 L) L s)

end Bridge434.Cech

