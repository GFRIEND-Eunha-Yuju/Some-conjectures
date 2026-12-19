import Mathlib

namespace Bridge434.Cech

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1400

theorem etale_away_of_dvd {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
    {t s : D} (h : t ∣ s) [Algebra.Etale R (Localization.Away t)]
    (B : Type*) [CommRing B] [Algebra D B] [Algebra R B] [IsScalarTower R D B]
    [IsLocalization.Away s B] : Algebra.Etale R B := by
  obtain ⟨u, rfl⟩ := h
  letI := IsLocalization.Away.mul' (Localization.Away t)
    (Localization.Away (algebraMap D (Localization.Away t) u)) t u
  exact Algebra.Etale.of_equiv ((IsLocalization.algEquiv (.powers (t * u))
    (Localization.Away (algebraMap D (Localization.Away t) u)) B).restrictScalars R)

end Bridge434.Cech
