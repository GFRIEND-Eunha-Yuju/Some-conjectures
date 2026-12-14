import Q472Short.Finite
import Q472.Abelian.Torsion
import Q472.Abelian.ProjectiveCompile

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472Short
open Q472.Abelian

variable {k : Type*} [Field k] [NumberField k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom]

local instance comm : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

/-- All multiplication fibres required by the projective division tests are finite. -/
theorem finiteGeometric (m : ℕ) (hm : 2 ≤ m) (y : GeometricPoints G) :
    {z : GeometricPoints G | m • z = y}.Finite :=
  finite_fibre_of_torsion
    (finite_setOf_pow_eq_one (L := AlgebraicClosure k) G (show 1 ≤ m by omega)) y

end Q472Short

#print axioms Q472Short.finiteGeometric
