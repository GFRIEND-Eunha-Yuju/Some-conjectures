import Mathlib

open NumberField

namespace Bridge434.Cech
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1400


theorem exists_etale_away_of_ramificationIdx_eq_one
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (p : Ideal (𝓞 L)) [p.IsPrime] (h : p.ramificationIdx (𝓞 K) = 1) :
    ∃ s ∉ p, Algebra.Etale (𝓞 K) (Localization.Away s) := by
  letI : Algebra.FinitePresentation (𝓞 K) (𝓞 L) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.IsUnramifiedAt (𝓞 K) p := Ideal.ramificationIdx_eq_one_iff.mp h
  letI : Algebra.IsEtaleAt (𝓞 K) p :=
    Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := 𝓞 K) p
  exact Algebra.exists_etale_of_isEtaleAt (R := 𝓞 K) p

end Bridge434.Cech
