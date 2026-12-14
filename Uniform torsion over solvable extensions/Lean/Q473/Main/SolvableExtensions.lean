import Q473.Main.Torus
import Q473.Variety.Analytic

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge

def ComplexComparisonAll : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ A : AbelianVariety K, AnalyticUniformisation A) ∧
    ∀ B : AbelianVariety (AlgebraicClosure K), AnalyticUniformisation B

theorem ComplexComparisonAll.integral (h : ComplexComparisonAll) : IntegralComparison :=
  fun {K} _ _ A => ((h K).1 A).integral
end Q473.Main
