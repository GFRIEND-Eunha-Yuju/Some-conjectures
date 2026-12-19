import WholeCriterion
import WholeProgram

/-! # Theorem 3.2 with the atlas form of Definition 3.1

The algorithm is fixed independently of all the geometric data. Its input is
only a finite arithmetic code; the certificates are a promise on the represented
stack. The exact output is interpreted by `PlaceBoundary.Answer`, including
Galois representatives and enumeration of the essential image without repeats.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v
namespace Positive.Whole
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep

/-- The interpretation uses all of the integral equations, including the
multiplication table. No part of a geometric certificate is an input word. -/
def EnumeratesWithCertificates (g : Input →. Reply) : Prop :=
  ∀ (c : Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      CertificateCondition D h.generic → ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

/-- On every integral presentation satisfying the condition, the very same
program terminates with the certified unique exact list. -/
theorem program_of_condition : EnumeratesWithCertificates.{u,v} program.{u,v} := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE cond
  exact unique_answer (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE (certificates_of_condition T h.generic cond))

/-- The arithmetic input is supplied by the imported effective arithmetic
results. The partial recursive witness precedes all codes, number fields,
stack interpretations and certificate hypotheses. -/
theorem theorem_3_2 :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g :=
  ⟨program.{u,v},partrec_program,partrec_count (partrec_answers partrec_program),
    program_of_condition⟩

#print axioms program_of_condition
#print axioms theorem_3_2
end Positive.Whole
end
