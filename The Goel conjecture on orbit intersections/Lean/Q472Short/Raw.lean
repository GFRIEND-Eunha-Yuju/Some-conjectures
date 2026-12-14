import Q472Short.Actual

/-!
# Orbit search on finite projective data

The existence of a geometric interpretation is a proposition. It is used to prove
termination of the finite chart searches, the affine identities and correctness.
The algorithm evaluates the equations and the formulas on coordinates.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472Short.Raw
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
      (fg : Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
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

section Abstract
variable {K : Type} [Field K] [DecidableEq K] {d s : ℕ}
    {P : FormulaInput.Input K d s} {fs gs : List (Piece K (Fin d) d)}

private theorem normalized (h : ValidOver K P fs gs) : Ready P := by
  cases h with
  | intro _ M _ _ _ _ _ => exact ready M

private theorem groupLaws (h : ValidOver K P fs gs) : Laws (normalized h) := by
  cases h with
  | intro _ M _ _ _ _ _ => exact laws M

variable [NumberField K] {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Encodable S] [DecidableEq S]
    (A : Rings K R S d) (hA : A.Geometric) (codes : Chart.Codes K S)

section Division

set_option maxHeartbeats 270000

private def targetData (x : Point P) : Projective.Data R S d s :=
  FormulaInput.data A P x.val (pivot x.val x.nz)

private def chartCoord : Fin (d+1) → S :=
  Fin.cons A.z (A.incl ∘ A.X)

private theorem eval_chartCoord (v : Fin (d+1) → K) (i : Fin (d+1)) :
    A.aux v (chartCoord A i) = v i := by
  cases i using Fin.cases with
  | zero => exact A.aux_z v
  | succ j =>
    change A.aux v (A.incl (A.X j)) = v j.succ
    rw [A.restrict, A.base_X]
    rfl

include hA in
private theorem finiteSystem (h : ValidOver K P fs gs) (m : ℕ) (hm : 2 ≤ m) (x : Point P)
    (i : Fin d) (b : R × (Fin d → R)) (hb : b ∈ Projective.branches (targetData A x) m) :
    Module.Finite K (S ⧸ Ideal.span (Set.range (Projective.system (targetData A x) i b))) := by
  cases h with
  | @intro G _ _ _ _ M geom _ _ _ _ =>
    let _ := pointGroup M
    exact (coordinates A (codec M)).finite
      (realizes A hA (codec M) geom)
      (Q472Short.finiteGeometric G) x m hm i b hb

private def makePiece (h : ValidOver K P fs gs) (m : ℕ) (hm : 2 ≤ m)
    (x : Point P) (i : Fin d) (b : {b // b ∈ Projective.branches (targetData A x) m}) :
    Chart.Piece K (Point P) :=
  Chart.ofFinite codes (Projective.system (targetData A x) i b.val)
    (finiteSystem A hA h m hm x i b.val b.property)
    (chartCoord A) A.aux (eval_chartCoord A)
    (fun v => readCore (normalized h) (Fin.tail v))

/-- The computational fields of the division atlas, constructed directly
from the normalized target and the finite lists of equations. -/
private def charts (h : ValidOver K P fs gs) (m : ℕ) (hm : 2 ≤ m) (x : Point P) :
    List (Chart.Piece K (Point P)) :=
  (List.finRange d).flatMap fun i =>
    (Projective.branches (targetData A x) m).attach.map (makePiece A hA codes h m hm x i)

end Division

/-- Establish correctness at the level of an abstract coordinate group,
keeping the concrete charts out of the matrix argument. -/
private def decideMaps {X : Type} [AddCommGroup X] [DecidableEq X]
    (noeth : IsNoetherian ℤ X) (f g : X → X)
    (hf : AffineIdentity f) (hg : AffineIdentity g) (tests : FibreTests X) (p q : X) :
    { b : Bool // b = true ↔ ∃ n m : ℕ, f^[n] p = g^[m] q } := by
  letI : IsNoetherian ℤ X := noeth
  refine ⟨Witness.runJobs @Dispatch.solve (pointJobs f g hf hg tests p q), ?_⟩
  have hc := compileGroup_hit (additivePart f hf) (additivePart g hg) tests p q (f 0) (g 0)
  rw [restore, restore] at hc
  exact (Witness.runJobs_iff @Dispatch.solve @Dispatch.solve_iff
    (pointJobs f g hf hg tests p q)).trans hc.symm

variable (basis : FieldRoots.Data K) (p q : Point P) (h : ValidOver K P fs gs)

/-- Decide the intersection using only the data of the presentation. -/
private def abstractDecision :
    { b : Bool // b = true ↔ ∃ n m : ℕ, (evalCore (normalized h) fs)^[n] p =
      (evalCore (normalized h) gs)^[m] q } := by
  letI := groupCore (normalized h) (groupLaws h)
  have cover : ∀ m : ℕ, ∀ hm : 2 ≤ m, ∀ x y : Point P,
      (∃ c ∈ charts A hA codes h m hm x, ∃ v, c.test v = true ∧ c.readPoint v = y) ↔
        m • y = x := by
    intro m hm x y
    cases h with
    | @intro G _ _ _ _ M geom _ _ _ _ =>
      let _ := pointGroup M
      let C := coordinates A (codec M)
      exact Atlas.atlas_iff codes
        (C.input (realizes A hA (codec M) geom)
          (Q472Short.finiteGeometric G) x) m hm y
  refine decideMaps ?_
    (evalCore (normalized h) fs) (evalCore (normalized h) gs) ?_ ?_
    (Chart.fibreTests (FieldRoots.roots basis) (charts A hA codes h) cover
      (FieldRoots.roots_spec basis)) p q
  · cases h with
    | intro fg M _ _ _ _ _ => exact coordinates_noetherian (pointEquiv M) fg
  · cases h with
    | intro _ M _ F _ hf _ =>
      exact affine_of_scheme (pointEquiv M) F _ (evaluate_spec M fs _ hf)
  · cases h with
    | intro _ M _ _ H _ hg =>
      exact affine_of_scheme (pointEquiv M) H _ (evaluate_spec M gs _ hg)

end Abstract

variable (D : Definition) {d s : ℕ} (P : FormulaInput.Input (Scalars D) d s)
    (fs gs : List (Piece (Scalars D) (Fin d) d))

variable (p q : Point P) (h : Valid D P fs gs)

private def checkedDecision :
    { b : Bool // b = true ↔ ∃ n m : ℕ, (evalCore (normalized h) fs)^[n] p =
      (evalCore (normalized h) gs)^[m] q } :=
  letI := PolyRing.encodable (frame D)
  let basis := InputBasis.data (frame D)
  letI := basis.operations
  abstractDecision (PolyRing.rings (Scalars D) d) (PolyRing.geometric (Scalars D) d)
    (Codes.ofOperations (Scalars D) (PolyRing.Poly (Scalars D) (d+1))) basis p q h

def decision : Bool := (checkedDecision D P fs gs p q h).val

theorem decision_iff :
    decision D P fs gs p q h = true ↔
      ∃ n m : ℕ, (evalCore (normalized h) fs)^[n] p =
        (evalCore (normalized h) gs)^[m] q :=
  (checkedDecision D P fs gs p q h).property

/-- Recover a pair of original times when the orbits intersect. -/
def witness : Option (ℕ × ℕ) :=
  Witness.recoverCore (evalCore (normalized h) fs)
    (evalCore (normalized h) gs) p q (decision D P fs gs p q h)
    (decision_iff D P fs gs p q h)

private theorem coordinate_spec :
    match witness D P fs gs p q h with
    | none => ∀ n m : ℕ, (evalCore (normalized h) fs)^[n] p ≠
        (evalCore (normalized h) gs)^[m] q
    | some t => (evalCore (normalized h) fs)^[t.1] p =
        (evalCore (normalized h) gs)^[t.2] q :=
  Recovery.recover_spec (fun n => (evalCore (normalized h) fs)^[n] p)
    (fun m => (evalCore (normalized h) gs)^[m] q)
    (decision D P fs gs p q h) (decision_iff D P fs gs p q h)

/-- The result holds in every rational interpretation of the two formula
lists. The interpretation does not have to be the one proving validity. -/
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
        (fun x => x ≫ H)^[m] (decode M q).toMul := by
  let _ := pointGroup M
  have ht := Witness.times_iff (pointEquiv M) F H (evaluate M fs) (evaluate M gs)
    (evaluate_spec M fs _ hf) (evaluate_spec M gs _ hg) p q
  have hc := coordinate_spec D P fs gs p q h
  cases hw : witness D P fs gs p q h with
  | none =>
    rw [hw] at hc
    exact fun n m he => hc n m ((ht n m).mpr he)
  | some t =>
    rw [hw] at hc
    exact (ht t.1 t.2).mp hc

end Q472Short.Raw

#check Q472Short.Raw.witness
#print axioms Q472Short.Raw.witness_spec
