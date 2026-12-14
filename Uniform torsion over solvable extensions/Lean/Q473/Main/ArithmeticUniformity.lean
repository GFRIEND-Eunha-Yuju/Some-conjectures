import Q473.Division.SimpleComplete
import Q473.ModelBridge.GeometricIsogeny

import Q473.Main.GroundColeman
import Q473.Division.PoincareComplete
import Q473.Division.FiniteQuotientComplete

namespace Q473.Main
open Q473.Division Q473.Variety Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge

/-- The ground-field form of Coleman alone supplies both catalogues.
No fine moduli space or general-type statement is used in this implication. -/
theorem uniform_bounds_of_ground_coleman {g d : ℕ} (hg : 0 < g)
    (ground : NaturalColeman) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  have uniform := analytic_from_geometric_uniformisation analytic
  have c : IntegralComparison := uniform.1.integral
  have geom := geometric_of_ground_coleman c.actions ground
  obtain ⟨_, productJZ, jz⟩ := all_order_lattices_of_comparison uniform.1 semisimple lattices g d
  exact torsion_bounds_of_coleman (naturalColeman_iff_product.mp ground)
    (geometric_of_naturalGeometricColeman geom g d hg) uniform
    (isogenyDecomposition_of_geometric analytic
      (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K))
      (geometricIsogenyDecomposition poincare)) jz productJZ
    (finite_quotients_of_comparison (quotients_of_finite_etale quotients) (fun A => c.complex A))

end Q473.Main
