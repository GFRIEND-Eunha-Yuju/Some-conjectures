import Q473.DepthBridge.FiniteDimensions
import Q473.ModelBridge.Actual

/-! A single catalogue for all bounded powers and bounded field degrees. -/

noncomputable section
namespace Q473.DepthBridge

open Q473.ModelBridge Q473.Variety

/-- The products need not be chosen from the non-CM family. -/
structure ProductEntry (a D : ℕ) where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  variety : AbelianVariety K
  dimension : variety.dim ≤ a
  degree : Module.finrank ℚ K ≤ D

attribute [instance] ProductEntry.field ProductEntry.numberField

abbrev productOrder {a D : ℕ} (A : ProductEntry a D) :=
  ↥(fixedEndRing A.variety ⊥)

def ProductColeman : Prop :=
  ∀ a D : ℕ, ∃ s : Set (ProductEntry a D), s.Finite ∧
    ∀ i : ProductEntry a D, ∃ j ∈ s, Nonempty (productOrder i ≃+* productOrder j)

theorem productColeman_of_dimensions
    (fixed : ∀ a D n : ℕ, n ≤ a →
      ∃ s : Set {i : ProductEntry a D // i.variety.dim = n}, s.Finite ∧
        ∀ i : {i : ProductEntry a D // i.variety.dim = n}, ∃ j ∈ s,
          Nonempty (productOrder i.val ≃+* productOrder j.val)) :
    ProductColeman := by
  intro a D
  exact finite_orders_bounded_dim (fun i : ProductEntry a D => productOrder i)
    (fun i => i.variety.dim) a (fun i => i.dimension) (fixed a D)

end Q473.DepthBridge
