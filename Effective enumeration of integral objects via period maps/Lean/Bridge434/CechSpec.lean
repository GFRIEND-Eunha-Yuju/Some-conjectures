import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech
universe u

variable (R : Type u) {D : Type u} (B : Type u)
    [CommRing R] [CommRing D] [CommRing B] [Algebra R D] [Algebra D B]
    [Algebra R B] [IsScalarTower R D B]

theorem away_prime_lift (s : D) [IsLocalization.Away s B]
    (p : PrimeSpectrum D) (hs : s ∉ p.asIdeal) :
    ∃ x : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap D B) x = p ∧
      PrimeSpectrum.comap (algebraMap R B) x = PrimeSpectrum.comap (algebraMap R D) p := by
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap D B)) := by
    rw [PrimeSpectrum.localization_away_comap_range B s]
    exact hs
  obtain ⟨x, hx⟩ := hp
  refine ⟨x, hx, ?_⟩
  rw [IsScalarTower.algebraMap_eq R D B, PrimeSpectrum.comap_comp_apply, hx]

theorem away_spec_etale [Algebra.Etale R B] (s : D) [IsLocalization.Away s B]
    (p : PrimeSpectrum D) (hs : s ∉ p.asIdeal) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) ∧
      ∃ x : Spec (CommRingCat.of B),
        Spec.map (CommRingCat.ofHom (algebraMap R B)) x =
          Spec.map (CommRingCat.ofHom (algebraMap R D)) p := by
  constructor
  · apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.etale_algebraMap.mpr inferInstance
  · obtain ⟨x, _, hx⟩ := away_prime_lift R B s p hs
    exact ⟨x, hx⟩

#print axioms away_spec_etale
end Bridge434.Cech
