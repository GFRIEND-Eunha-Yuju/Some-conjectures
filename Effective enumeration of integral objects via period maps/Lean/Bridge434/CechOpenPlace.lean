import IntEverywhere
import CechHasPlace
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith

namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

variable (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))

def placeOpen : (Spec (CommRingCat.of (𝓞 K))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ s})ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

theorem placeOpen_iff (v : FinPlace K) :
    (¬ ∀ a ∈ s, a ∈ v.asIdeal) ↔
      (⟨v.asIdeal, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ Set.range (placeOpen K s).ι := by
  rw [Scheme.Opens.range_ι]
  change (¬ ∀ a ∈ s, a ∈ v.asIdeal) ↔
    (⟨v.asIdeal, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∉
      PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ s}
  rw [PrimeSpectrum.mem_zeroLocus]
  exact not_congr ⟨fun h _ ha => h _ ha, fun h _ ha => h ha⟩

instance placeOpen_compact : CompactSpace (placeOpen K s) := by
  change CompactSpace ↥((PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ s})ᶜ :
    Set (PrimeSpectrum (𝓞 K)))
  infer_instance

end
end Bridge434.Cech
