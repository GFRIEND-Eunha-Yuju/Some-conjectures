import Q476.GeomUnitGeneric
import Q476.GeomNormalTransfer
import Q476.GeomNormalValuation

/-! The local assumption used in specializing the pullback degree. -/

namespace Q476.GeomLocalValuation

open Algo

universe u
variable {L : Type u} [Field L] {d : ℕ}

def Condition (S : Set (NormalPoint L d)) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra L E] (y : Fin d → E) (j : Fin d),
    y j = 1 → (∃ z ∈ S, z.val j ≠ 0) → GeomUnitGeneric.Homogeneous S y →
    Algebra.FiniteType L (Algebra.adjoin L (Set.range y)) →
    IsNoetherianRing (Algebra.adjoin L (Set.range y)) →
    Algebra.trdeg L (Algebra.adjoin L (Set.range y)) = 2 →
    ∀ (p : Ideal (Algebra.adjoin L (Set.range y))) [p.IsPrime],
      Algebra.trdeg L (Algebra.adjoin L (Set.range y) ⧸ p) = 1 →
      ValuationRing (Localization.AtPrime p)

theorem of_normal (S : Set (NormalPoint L d)) (normal : GeomAffine.Normal S) :
    Condition S := by
  intro E _ _ y j unit hne generic ft noeth dim p _ tr
  letI := GeomNormalTransfer.normal S normal y j unit hne generic
  exact GeomNormalValuation.valuation_atPrime L p dim tr

end Q476.GeomLocalValuation
