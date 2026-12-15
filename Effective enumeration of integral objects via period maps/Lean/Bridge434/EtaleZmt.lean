import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.ZariskisMainTheorem

namespace Q478

theorem etale_zmt {D S : Type*} [CommRing D] [CommRing S] [Algebra D S]
    [Algebra.Etale D S] (P : Ideal S) [P.IsPrime] :
    ∃ r : S, r ∉ P ∧ IsIntegral D r ∧ ∀ x : S, ∃ m : ℕ, IsIntegral D (r ^ m * x) :=
  Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R := D) P)

end Q478
