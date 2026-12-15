import PositiveSAArrowSpace
import PositiveSAFiniteImage
import PositiveSAConnected
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem sa_arrow_finite {R X : SchFT ℂ} (s t : R ⟶ X)
    {n : ℕ} {U : Fin n → Set X.ratPt} (hU : SA.GoodCover Set.univ U)
    {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (a : ∀ i j, {r : R.ratPt // s.pt r ∈ U i ∧ t.pt r ∈ U j} → D)
    (ha : ∀ i j, Continuous (a i j)) :
    (⋃ i, ⋃ j, Set.range (a i j)).Finite := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : SATopology := SATopology.assemblyStep
  refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => ?_
  have := saArrowSpace s t (hU.sa i) (hU.sa j)
  exact sa_finite_image (a i j) (ha i j)

#print axioms sa_arrow_finite
end Positive
