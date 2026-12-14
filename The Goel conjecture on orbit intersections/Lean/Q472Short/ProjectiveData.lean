import Q472Short.Raw

/-!
# Orbit search on finite projective data

The existence of a geometric interpretation is a proposition. It is used to prove
termination of the finite chart searches, the affine identities and correctness.
The algorithm evaluates the equations and the formulas on coordinates.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472Short.ProjectiveData
open Q472 Q472.Abelian Q472.Abelian.FormulaInput Q472.Presentation
open Q472.FieldModel.Input

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

local instance comm {K : Type} [Field K] {G : Over (Spec (.of K))}
    [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom] : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

/-- A legal presentation has a geometric interpretation. No interpretation
is projected out of this proposition by the program. -/
inductive ValidOver (K : Type) [Field K] [DecidableEq K] {d s : ℕ}
    (P : FormulaInput.Input K d s)
    (fs gs : List (Piece K (Fin d) d)) : Prop where
  | intro {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
      [GeometricallyIntegral G.hom]
      (M : Meaning P K (Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G)))
      (geom : Meaning P (AlgebraicClosure K) (GeometricPoints G))
      (F H : G ⟶ G)
      (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
      (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H))) :
      ValidOver K P fs gs

abbrev Valid (D : Definition) {d s : ℕ}
    (P : FormulaInput.Input (Scalars D) d s)
    (fs gs : List (Piece (Scalars D) (Fin d) d)) : Prop :=
  ValidOver (Scalars D) P fs gs


variable (D : Definition) {d s : ℕ} (P : FormulaInput.Input (Scalars D) d s)
    (fs gs : List (Piece (Scalars D) (Fin d) d))
    (p q : Point P) (h : Valid D P fs gs)

abbrev FiniteGeneration (K : Type) [Field K] : Prop :=
  ∀ (G : Over (Spec (.of K))) [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom],
    Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G)

variable (mw : FiniteGeneration (Scalars D))

include mw h in
theorem liftValid : Raw.Valid D P fs gs := by
  cases h with
  | @intro G _ _ _ M geom F H hf hg =>
    exact Raw.ValidOver.intro (G := G) (mw G) M geom F H hf hg

def find : Option (ℕ × ℕ) :=
  Raw.witness D P fs gs p q (liftValid D P fs gs h mw)

theorem find_spec {G : Over (Spec (.of (Scalars D)))} [GrpObj G] [IsProper G.hom]
    [GeometricallyIntegral G.hom]
    (M : Meaning P (Scalars D) (Additive (Over.mk (𝟙 (Spec (.of (Scalars D)))) ⟶ G)))
    (F H : G ⟶ G)
    (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
    (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H))) :
    match find D P fs gs p q h mw with
    | none => ∀ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul ≠
        (fun x => x ≫ H)^[m] (decode M q).toMul
    | some (n,m) => (fun x => x ≫ F)^[n] (decode M p).toMul =
        (fun x => x ≫ H)^[m] (decode M q).toMul :=
  Raw.witness_spec D P fs gs p q (liftValid D P fs gs h mw) M F H hf hg

end Q472Short.ProjectiveData

#print axioms Q472Short.ProjectiveData.find_spec
