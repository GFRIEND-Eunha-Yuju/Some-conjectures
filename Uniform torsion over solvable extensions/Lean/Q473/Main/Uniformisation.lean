import Q473.Main.GeometricInputs
import Q473.DepthBridge.GeometricDimension
import Q473.ModelBridge.UniversalTori

noncomputable section
namespace Q473.Main
open Q473.Variety Q473.ModelBridge Q473.DepthBridge

theorem analytic_from_geometric_uniformisation (h : GeometricUniformisation) :
    UniformAnalyticInput := by
  constructor
  · intro K _ _
    let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    constructor
    · intro X
      obtain ⟨P, hd⟩ := exists_geometric_pullback X
      exact h.analytic X P hd
    · intro X
      obtain ⟨P, hd⟩ := exists_geometric_pullback X
      exact h.analytic X P hd
  · intro K _ _ ι
    let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    exact h.tori ι

end Q473.Main
