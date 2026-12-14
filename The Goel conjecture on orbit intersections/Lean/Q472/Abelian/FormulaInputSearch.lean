import Q472.Abelian.FormulaInputErase
import Q472.Abelian.PolyRingInput
import Q472.Abelian.InputBasis
import Q472.Presentation.Witness

/-!
A search interface with finite projective formula lists. Both coordinate
rings and the point type are constructed from the input. The equivalence
with the scheme points occurs only in proofs of correctness.
-/
open CategoryTheory AlgebraicGeometry
open scoped MonObj
namespace Q472.Abelian.FormulaInput
open Q472.Presentation
set_option maxHeartbeats 1800000

variable (solve : ∀ {d : ℕ}, MatInstance d → ℕ → ℕ → Bool)
  (hs : ∀ {d : ℕ} (c : MatInstance d) (r s : ℕ),
    solve c r s = true ↔ Prefix.Tail c r s)
variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {d s : ℕ} {P : Input K d s}
    {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom]

local instance commFormula : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable (fg : Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
  (finite : ∀ m : ℕ, 2 ≤ m → ∀ y : GeometricPoints G,
    {z : GeometricPoints G | m • z = y}.Finite)
  (field : Arithmetic.Frame K)
  (M : Meaning P K (Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G)))
  (geom : Meaning P (AlgebraicClosure K) (GeometricPoints G))
  (F H : G ⟶ G)
  (fs gs : List (Piece K (Fin d) d))
  (hf : Represents M fs (fun x => Additive.ofMul (x.toMul ≫ F)))
  (hg : Represents M gs (fun x => Additive.ofMul (x.toMul ≫ H)))
  (p q : Point P)

def decision : Bool :=
  letI := groupCore (ready M) (laws M)
  letI := PolyRing.encodable field
  let C₀ : Codec P (Point P) :=
    { meaning :=
        { rep := fun w x => M.rep w (decode M x)
          nonzero := (onPoints M).nonzero
          scale := (onPoints M).scale
          projective := (onPoints M).projective
          equations := (onPoints M).equations
          cover := (onPoints M).cover
          origin := (onPoints M).origin
          subtraction := (onPoints M).subtraction }
      write := Point.val
      write_spec := (codec M).write_spec
      pivot := fun x => pivot x.val x.nz
      pivot_spec := (codec M).pivot_spec
      read := readCore (ready M)
      read_spec := (codec M).read_spec }
  let C := coordinates (PolyRing.rings K d) C₀
  Witness.decisionCore @solve (coordinates_noetherian (pointEquiv M) fg)
    (evalCore (ready M) fs) (evalCore (ready M) gs)
    (affine_of_scheme (pointEquiv M) F _ (evaluate_spec M fs _ hf))
    (affine_of_scheme (pointEquiv M) H _ (evaluate_spec M gs _ hg))
    (Witness.testsCore C (InputBasis.data field)
      (C.finite (realizes _ (PolyRing.geometric K d) (codec M) geom) finite)) p q

include hs in
theorem decision_spec :
    decision @solve fg finite field M geom F H fs gs hf hg p q = true ↔
    ∃ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul =
      (fun x => x ≫ H)^[m] (decode M q).toMul := by
  letI := pointGroup M
  letI := PolyRing.encodable field
  exact Witness.decision_iff @solve @hs fg finite (InputBasis.data field)
    (coordinates (PolyRing.rings K d) (codec M))
    (realizes _ (PolyRing.geometric K d) (codec M) geom)
    (pointEquiv M) F H (evaluate M fs) (evaluate M gs)
    (evaluate_spec M fs _ hf) (evaluate_spec M gs _ hg) p q

include hs in
theorem encoded_spec :
    decision @solve fg finite field M geom F H fs gs hf hg p q = true ↔
    ∃ n m : ℕ, (evaluate M fs)^[n] p = (evaluate M gs)^[m] q := by
  letI := pointGroup M
  letI := PolyRing.encodable field
  exact Witness.encoded_iff @solve @hs fg finite (InputBasis.data field)
    (coordinates (PolyRing.rings K d) (codec M))
    (realizes _ (PolyRing.geometric K d) (codec M) geom)
    (pointEquiv M) F H (evaluate M fs) (evaluate M gs)
    (evaluate_spec M fs _ hf) (evaluate_spec M gs _ hg) p q

def witness : Option (ℕ × ℕ) :=
  Witness.recoverCore (evalCore (ready M) fs) (evalCore (ready M) gs) p q
    (decision @solve fg finite field M geom F H fs gs hf hg p q)
    (encoded_spec @solve @hs fg finite field M geom F H fs gs hf hg p q)

include hs in
theorem witness_spec :
    match witness @solve @hs fg finite field M geom F H fs gs hf hg p q with
    | none => ∀ n m : ℕ, (fun x => x ≫ F)^[n] (decode M p).toMul ≠
        (fun x => x ≫ H)^[m] (decode M q).toMul
    | some (n, m) => (fun x => x ≫ F)^[n] (decode M p).toMul =
        (fun x => x ≫ H)^[m] (decode M q).toMul := by
  letI := pointGroup M
  have ht := Witness.times_iff (pointEquiv M) F H (evaluate M fs) (evaluate M gs)
    (evaluate_spec M fs _ hf) (evaluate_spec M gs _ hg) p q
  have h := Recovery.recover_spec (fun n => (evalCore (ready M) fs)^[n] p)
    (fun m => (evalCore (ready M) gs)^[m] q)
    (decision @solve fg finite field M geom F H fs gs hf hg p q)
    (encoded_spec @solve @hs fg finite field M geom F H fs gs hf hg p q)
  unfold witness Witness.recoverCore
  cases hw : Recovery.recover (fun n => (evalCore (ready M) fs)^[n] p)
      (fun m => (evalCore (ready M) gs)^[m] q)
      (decision @solve fg finite field M geom F H fs gs hf hg p q)
      (encoded_spec @solve @hs fg finite field M geom F H fs gs hf hg p q) with
  | none =>
    rw [hw] at h
    exact fun n m he => h n m ((ht n m).mpr he)
  | some t =>
    rw [hw] at h
    exact (ht t.1 t.2).mp h

end Q472.Abelian.FormulaInput
