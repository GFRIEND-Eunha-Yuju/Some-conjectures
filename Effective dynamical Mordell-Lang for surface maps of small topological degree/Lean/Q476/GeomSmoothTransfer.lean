import Q476.GeomLocalValuation
import Q476.GenericSmoothValuation

namespace Q476.GeomSmoothTransfer
open Algo
universe u
variable {L : Type u} [Field L] {d : ℕ}

/-- Smoothness over the algebraically closed base on standard affine charts. -/
def Smooth (S : Set (NormalPoint L d)) : Prop :=
  ∀ j : Fin d, (∃ x ∈ S, x.val j ≠ 0) → Algebra.FormallySmooth L (GeomAffine.Ring S j)

theorem local_valuation [CharZero L] (S : Set (NormalPoint L d)) (smooth : Smooth S) :
    GeomLocalValuation.Condition S := by
  intro E _ _ y j unit hne generic ft noeth dim p _ tr
  obtain ⟨e⟩ := GeomNormalTransfer.equiv S y j unit generic
  letI := smooth j hne
  letI : Algebra.FormallySmooth L (Algebra.adjoin L (Set.range y)) :=
    Algebra.FormallySmooth.of_equiv e
  exact GenericSmoothValuation.valuation_atPrime L p dim tr

end Q476.GeomSmoothTransfer
