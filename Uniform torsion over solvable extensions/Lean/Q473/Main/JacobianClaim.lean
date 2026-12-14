import Q473.Main.Original
import Q473.CountBridge.FixedWeakLang
import Q473.CountBridge.SheafHilbert

namespace Q473.Main
open Q473.Variety Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height

/-- Goel, 2612.01578v1, Theorem 1.2, ground-field part only.
The implication is an explicit external input. -/
def GoelTheorem : Prop := WeakLang → FixedGroundColeman

theorem solvable_torsion_of_jacobian {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  have lang := weakLang_of_fixed_jacobian jacobian (coordinateHyperplaneHilbert_of_serre serre)
  exact solvable_torsion hg hd (goel lang) analytic semisimple lattices poincare quotients

end Q473.Main
