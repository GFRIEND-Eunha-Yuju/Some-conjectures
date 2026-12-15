import CechOpenPlace

open AlgebraicGeometry NumberField

namespace Bridge434.Cech

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem placeOpen_nonempty (K : IntermediateField ℚ ℂ) [NumberField K]
    (s : List (𝓞 K)) (hs : ∃ a ∈ s, a ≠ 0) : Nonempty (placeOpen K s).toScheme := by
  obtain ⟨a, ha, hn⟩ := hs
  rw [Scheme.Opens.nonempty_iff]
  refine ⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum (𝓞 K)), ?_⟩
  change (⟨⊥, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∉
    PrimeSpectrum.zeroLocus {z : 𝓞 K | z ∈ s}
  rw [PrimeSpectrum.mem_zeroLocus]
  intro h
  exact hn (Ideal.mem_bot.mp (h (show a ∈ {z : 𝓞 K | z ∈ s} from ha)))

end Bridge434.Cech
