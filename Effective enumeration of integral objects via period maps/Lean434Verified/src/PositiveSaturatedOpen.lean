import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace Positive

theorem open_image_basic {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (h : IsOpenMap (PrimeSpectrum.comap φ)) (p : PrimeSpectrum A) (z : A)
    (hz : z ∉ p.asIdeal) :
    ∃ t : R, t ∉ (PrimeSpectrum.comap φ p).asIdeal ∧
      ∀ q : PrimeSpectrum R, t ∉ q.asIdeal →
        ∃ p' : PrimeSpectrum A, PrimeSpectrum.comap φ p' = q ∧ z ∉ p'.asIdeal := by
  have hp : PrimeSpectrum.comap φ p ∈
      PrimeSpectrum.comap φ '' (PrimeSpectrum.basicOpen z : Set (PrimeSpectrum A)) :=
    ⟨p, (PrimeSpectrum.mem_basicOpen z p).mpr hz, rfl⟩
  obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ht, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp
      (h _ (PrimeSpectrum.basicOpen z).isOpen)
  refine ⟨t, (PrimeSpectrum.mem_basicOpen t _).mp ht, ?_⟩
  intro q hq
  obtain ⟨p', hz', he⟩ := hs ((PrimeSpectrum.mem_basicOpen t q).mpr hq)
  exact ⟨p', he, (PrimeSpectrum.mem_basicOpen z p').mp hz'⟩

#print axioms open_image_basic
end Positive
