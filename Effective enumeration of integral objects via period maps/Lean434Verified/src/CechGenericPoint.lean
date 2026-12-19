import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech

universe u

theorem genericPoint_mem_range {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Etale f] (hX : Nonempty X)
    (v : PrimeSpectrum R) (hv : v.asIdeal = ⊥) : v ∈ Set.range f := by
  obtain ⟨x⟩ := hX
  have h : v ≤ (f x : PrimeSpectrum R) := by
    change v.asIdeal ≤ (f x : PrimeSpectrum R).asIdeal
    rw [hv]
    exact bot_le
  exact ((PrimeSpectrum.le_iff_specializes _ _).mp h).mem_open
    f.isOpenMap.isOpen_range ⟨x, rfl⟩

end Bridge434.Cech
