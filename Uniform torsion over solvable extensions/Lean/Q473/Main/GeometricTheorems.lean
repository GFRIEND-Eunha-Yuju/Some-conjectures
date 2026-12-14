import Q473.PrimeBridge.TorusOrder
import Q473.Main.SolvableExtensions
import Q473.DepthBridge.ActualProducts
import Q473.ModelBridge.AnalyticBetti
import Q473.ModelBridge.Poincare

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge

variable {g d : ℕ}

def chosenHomology (comparison : ComplexComparisonAll) (i : Member g d) :=
  analyticBetti i ((comparison i.K).1 i.variety)

def chosenTorus (comparison : ComplexComparisonAll) (i : Member g d) :
    TorusAction i (chosenHomology comparison i) :=
  analyticBettiTorus i ((comparison i.K).1 i.variety)

theorem chosenTorus_continuous (comparison : ComplexComparisonAll) (i : Member g d) :
    let T := chosenTorus comparison i
    letI := i.variety.analyticTopology T.embedding
    Continuous T.torus ∧ Continuous T.torus.symm :=
  analyticBettiTorus_continuous i ((comparison i.K).1 i.variety)

def AnalyticDecomposition (comparison : ComplexComparisonAll) (g d : ℕ) : Prop :=
  ∀ i : Member g d, PoincareData i.variety (fun a : MemberOrder i =>
    matrixAction (chosenHomology comparison i)
      (homologyCoordinates (chosenTorus comparison i).rank) a)
end Q473.Main
