import EtaleLift
import ArrowRigidity

namespace Q478.External

theorem etale_unique_lift_at {D S K : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsIntegrallyClosed D] [Field K] [Algebra D K] [IsFractionRing D K] [IsAlgClosed K]
    [CommRing S] [Algebra D S] [Algebra.Etale D S]
    (P : Ideal S) [P.IsPrime] [P.LiesOver (IsLocalRing.maximalIdeal D)] :
    ∃! f : S →ₐ[D] D, ∀ x, algebraMap D S (f x) - x ∈ P := by
  obtain ⟨f, hf⟩ := etale_lift_at (D := D) (K := K) P
  refine ⟨f, hf, fun g hg => ?_⟩
  apply arrow_rigidity g f ((Ideal.Quotient.mk P).comp (algebraMap D S))
  intro x
  exact (Ideal.Quotient.eq.mpr (hg x)).trans (Ideal.Quotient.eq.mpr (hf x)).symm

#print axioms etale_unique_lift_at
end Q478.External
