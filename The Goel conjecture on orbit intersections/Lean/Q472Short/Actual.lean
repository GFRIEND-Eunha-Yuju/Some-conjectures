import Q472Search.FromEquations
import Q472Short.Geometric

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472Short.Actual
open Q472 Q472.Abelian Q472.Abelian.FormulaInput
open Q472.FieldModel.Input

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

variable (D : Definition) {d s : ℕ}
    {G : Over (Spec (.of (Scalars D)))} [GrpObj G] [IsProper G.hom]
    [GeometricallyIntegral G.hom]
local instance comm : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable
    (fg : Group.FG (Over.mk (𝟙 (Spec (.of (Scalars D)))) ⟶ G))
    {P : FormulaInput.Input (Scalars D) d s}
    (M : Meaning P (Scalars D) (Additive (Over.mk (𝟙 (Spec (.of (Scalars D)))) ⟶ G)))
    (geom : Meaning P (AlgebraicClosure (Scalars D)) (GeometricPoints G))
    (F H : G ⟶ G) (fs gs : List (Piece (Scalars D) (Fin d) d))
    (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
    (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H)))
    (p q : Point P)

def witness : Option (ℕ × ℕ) :=
  FromEquations.run D fg (Q472Short.finiteGeometric G) M geom F H fs gs hf hg p q

theorem witness_spec :
    match witness D fg M geom F H fs gs hf hg p q with
    | none => ∀ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul ≠
        (fun x => x ≫ H)^[m] (decode M q).toMul
    | some (n,m) => (fun x => x ≫ F)^[n] (decode M p).toMul =
        (fun x => x ≫ H)^[m] (decode M q).toMul :=
  FromEquations.run_spec D fg (Q472Short.finiteGeometric G) M geom F H fs gs hf hg p q

end Q472Short.Actual

#print axioms Q472Short.Actual.witness_spec
