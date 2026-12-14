import Q473.PolarBridge.RightJZ
import Q473.DepthBridge.ActualFamily

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge
  AlgebraicGeometry CategoryTheory

/-- The fixed-order Jordan–Zassenhaus input is independent of the level. -/
def OppositeOrderJZ : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K F →
      RightJZ ↥(fixedEndRing X F)
end Q473.PolarBridge
