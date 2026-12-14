import Q472Short.ProjectiveData

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472Short.ProjectiveData
open Q472 Q472.Abelian Q472.Abelian.FormulaInput Q472.Presentation
open Q472.FieldModel.Input

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

local instance boolComm {K : Type} [Field K] {G : Over (Spec (.of K))}
    [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom] : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable (D : Definition) {d s : ℕ} (P : FormulaInput.Input (Scalars D) d s)
    (fs gs : List (Piece (Scalars D) (Fin d) d))
    (p q : Point P) (h : Valid D P fs gs)

variable (mw : FiniteGeneration (Scalars D))

def decideIntersection : Bool :=
  (find D P fs gs p q h mw).isSome

theorem decideIntersection_iff {G : Over (Spec (.of (Scalars D)))} [GrpObj G] [IsProper G.hom]
    [GeometricallyIntegral G.hom]
    (M : Meaning P (Scalars D) (Additive (Over.mk (𝟙 (Spec (.of (Scalars D)))) ⟶ G)))
    (F H : G ⟶ G)
    (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
    (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H))) :
    decideIntersection D P fs gs p q h mw = true ↔
      ∃ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul =
        (fun x => x ≫ H)^[m] (decode M q).toMul := by
  have hs := find_spec D P fs gs p q h mw M F H hf hg
  unfold decideIntersection
  cases e : find D P fs gs p q h mw with
  | none =>
    rw [e] at hs
    exact ⟨fun hfalse => Bool.false_ne_true hfalse |>.elim,
      fun ⟨n,m,he⟩ => (hs n m he).elim⟩
  | some t =>
    rw [e] at hs
    exact ⟨fun _ => ⟨t.1, t.2, hs⟩, fun _ => rfl⟩

end Q472Short.ProjectiveData

#print axioms Q472Short.ProjectiveData.decideIntersection_iff
