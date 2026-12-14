import Q472Short.Boolean
import Mordell.MordellWeil.Main

/-!
# Orbit search on finite projective data

The existence of a geometric interpretation is a proposition. It is used to prove
termination of the finite chart searches, the affine identities and correctness.
The algorithm evaluates the equations and the formulas on coordinates.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472Short.Complete
open Q472Short.ProjectiveData
open Q472 Q472.Abelian Q472.Abelian.FormulaInput Q472.Presentation
open Q472.FieldModel.Input

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

local instance comm {K : Type} [Field K] {G : Over (Spec (.of K))}
    [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom] : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable (D : Definition) {d s : ℕ} (P : FormulaInput.Input (Scalars D) d s)
    (fs gs : List (Piece (Scalars D) (Fin d) d))
    (p q : Point P) (h : Valid D P fs gs)

theorem generation : FiniteGeneration (Scalars D) :=
  by
    intro G hG hp hi
    exact Faltings.group_fg_of_numberField (Scalars D) G

def witness : Option (ℕ × ℕ) :=
  ProjectiveData.find D P fs gs p q h (generation D)

theorem witness_spec {G : Over (Spec (.of (Scalars D)))} [GrpObj G] [IsProper G.hom]
    [GeometricallyIntegral G.hom]
    (M : Meaning P (Scalars D) (Additive (Over.mk (𝟙 (Spec (.of (Scalars D)))) ⟶ G)))
    (F H : G ⟶ G)
    (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
    (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H))) :
    match witness D P fs gs p q h with
    | none => ∀ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul ≠
        (fun x => x ≫ H)^[m] (decode M q).toMul
    | some (n,m) => (fun x => x ≫ F)^[n] (decode M p).toMul =
        (fun x => x ≫ H)^[m] (decode M q).toMul :=
  ProjectiveData.find_spec D P fs gs p q h (generation D) M F H hf hg

def decideIntersection : Bool :=
  ProjectiveData.decideIntersection D P fs gs p q h (generation D)

theorem decideIntersection_iff {G : Over (Spec (.of (Scalars D)))} [GrpObj G] [IsProper G.hom]
    [GeometricallyIntegral G.hom]
    (M : Meaning P (Scalars D) (Additive (Over.mk (𝟙 (Spec (.of (Scalars D)))) ⟶ G)))
    (F H : G ⟶ G)
    (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
    (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H))) :
    decideIntersection D P fs gs p q h = true ↔
      ∃ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul =
        (fun x => x ≫ H)^[m] (decode M q).toMul :=
  ProjectiveData.decideIntersection_iff D P fs gs p q h (generation D) M F H hf hg

end Q472Short.Complete

#check Q472Short.Complete.witness
#print axioms Q472Short.Complete.generation
#print axioms Q472Short.Complete.witness_spec

#print axioms Q472Short.Complete.decideIntersection_iff
