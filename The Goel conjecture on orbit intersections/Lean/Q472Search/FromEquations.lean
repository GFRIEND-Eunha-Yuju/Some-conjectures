import Q472Search.Total
import Q472.FieldModel.Input
import Q472.Abelian.FormulaInputSearch

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472.FromEquations
open Q472.Abelian Q472.Abelian.FormulaInput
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
    (finite : ∀ m : ℕ, 2 ≤ m → ∀ y : GeometricPoints G,
      {z : GeometricPoints G | m • z = y}.Finite)
    {P : FormulaInput.Input (Scalars D) d s}
    (M : Meaning P (Scalars D) (Additive (Over.mk (𝟙 (Spec (.of (Scalars D)))) ⟶ G)))
    (geom : Meaning P (AlgebraicClosure (Scalars D)) (GeometricPoints G))
    (F H : G ⟶ G) (fs gs : List (Piece (Scalars D) (Fin d) d))
    (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
    (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H)))
    (p q : Point P)

def run : Option (ℕ × ℕ) :=
  FormulaInput.witness @Dispatch.solve @Dispatch.solve_iff fg finite (frame D) M geom
    F H fs gs hf hg p q

theorem run_spec :
    match run D fg finite M geom F H fs gs hf hg p q with
    | none => ∀ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul ≠
        (fun x => x ≫ H)^[m] (decode M q).toMul
    | some (n,m) => (fun x => x ≫ F)^[n] (decode M p).toMul =
        (fun x => x ≫ H)^[m] (decode M q).toMul :=
  FormulaInput.witness_spec @Dispatch.solve @Dispatch.solve_iff fg finite (frame D) M geom
    F H fs gs hf hg p q

end Q472.FromEquations

#print axioms Q472.FromEquations.run_spec
