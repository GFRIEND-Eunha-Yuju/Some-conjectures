import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.AlgebraicGeometry.Morphisms.Etale

namespace Q478

theorem etale_prime {D S : Type*} [CommRing D] [IsDomain D] [CommRing S]
    [Algebra D S] [Algebra.Etale D S] (P : Ideal S) [P.IsPrime] :
    ∃ Q : Ideal S, Q ≤ P ∧ Q.IsPrime ∧ Function.Injective (algebraMap D (S ⧸ Q)) := by
  obtain ⟨Q, hQP, hQ, hzero⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal D)) (q := P.under D) P bot_le
  refine ⟨Q, hQP, hQ, ?_⟩
  intro x y h
  apply sub_eq_zero.mp
  change x - y ∈ (⊥ : Ideal D)
  rw [Q.over_def (⊥ : Ideal D)]
  change algebraMap D S (x - y) ∈ Q
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change algebraMap D (S ⧸ Q) (x - y) = 0
  rw [map_sub, h, sub_self]

end Q478
