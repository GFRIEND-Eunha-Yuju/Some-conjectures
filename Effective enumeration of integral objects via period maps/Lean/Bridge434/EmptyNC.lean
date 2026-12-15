import OAI.NumberTheory.Vojta.FixedRank.Comparison

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace Q478.External

theorem empty_support (X : Scheme.{0}) : (vanishing (X := X) ∅).support = ⊥ := by
  have h : TopologicalSpace.Closeds.closure (∅ : Set X) = ⊥ := by
    ext x
    change x ∈ closure (∅ : Set X) ↔ x ∈ (∅ : Set X)
    rw [closure_empty]
  unfold vanishing
  rw [h, Scheme.IdealSheafData.vanishingIdeal_bot, Scheme.IdealSheafData.support_top]

variable {X : Scheme.{0}} {k : Type} [Field k] [CharZero k] [IsIntegral X]
    (π : X ⟶ sp k) [IsProper π] [Smooth π]

include π

theorem empty_snc : HasSimpleNormalCrossings (vanishing (X := X) ∅) :=
  (FixedRank.logFacts π).empty

theorem empty_nc : HasNormalCrossings (vanishing (X := X) ∅) :=
  (FixedRank.logFacts π).snc _ (empty_snc π)

end Q478.External
