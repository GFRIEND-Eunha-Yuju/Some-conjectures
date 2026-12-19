import WholeTheoremThree
import WholeGeometricCertificate

/-! # Applying Theorem 3.2 after descent from the algebraic closure

Keep the same arithmetic program and the same notion of answer. Only
the geometric premise changes: no number field of definition, section,
projective coordinates, or descent data are supplied by the caller. -/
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

def EnumeratesWithGeometricPatches (g : Input →. Reply) : Prop :=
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
      GeometricPatches D h.generic → ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

/-- Transfer the specification, not just a single run of the algorithm. -/
theorem enumerates_of_geometric {g : Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesWithGeometricPatches.{u,v} g := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE cond
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (chart_condition_of_geometric T cond)

theorem geometric_enumeration :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithGeometricPatches.{u,v} g := by
  obtain ⟨g,hg,hc,he⟩ := theorem_3_2.{u,v}
  exact ⟨g,hg,hc,enumerates_of_geometric he⟩

#print axioms enumerates_of_geometric
#print axioms geometric_enumeration
end Positive.Whole
end
