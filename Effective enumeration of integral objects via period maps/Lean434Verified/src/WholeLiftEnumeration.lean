import WholeLiftCertificate
import WholeTheoremThree

/-! # One enumeration program via the full normalization certificate

We apply Theorem 3.2 to the certificates built at one arbitrary complex
place. The two sufficient estimates below are *not* asserted to follow
from the local period condition. The code, the interpretation and the
unique exact answer are identical for both estimates.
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
universe u v i
namespace Positive.Whole
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

/-- The analytic data belong to the promise, never the input alphabet. -/
def EnumeratesWithLift (g : Input →. Reply)
    (test : ∀ {D : Atlas (Sp ℂ)} {J : ComplexAtlas D}, RealLocalLift.{i} J → Prop) : Prop :=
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
      (∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)), test L) →
      ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

theorem enumerates_of_lift {g : Input →. Reply} (hg : EnumeratesWithCertificates.{u,v} g)
    {test : ∀ {D : Atlas (Sp ℂ)} {J : ComplexAtlas D}, RealLocalLift.{i} J → Prop}
    (sufficesOn : ∀ {D : Atlas (Sp ℂ)} {J : ComplexAtlas D} (L : RealLocalLift.{i} J),
      test L → L.cover.SheetEstimate) : EnumeratesWithLift.{u,v,i} g test := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,L,ok⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (condition_of_estimated_lift T h.generic ⟨ρ,L,sufficesOn L ok⟩)

/-- The program does not depend on the place, the lift or the chosen
completion. The counter is partial recursive on the same input type. -/
theorem lift_enumeration :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithLift.{u,v,i} g (fun L => L.cover.SheetEstimate) ∧
      EnumeratesWithLift.{u,v,i} g (fun L => PlaceBoundary.BigOnSome L.cover) := by
  obtain ⟨g,hg,hc,he⟩ := theorem_3_2.{u,v}
  refine ⟨g,hg,hc,enumerates_of_lift he (fun _ h => h),enumerates_of_lift he ?_⟩
  intro D J L big
  exact L.cover.sheetEstimate_of_deep
    (L.cover.deepEstimate_of_single (L.cover.singleModelEstimate_of_big_boundary big))

#print axioms enumerates_of_lift
#print axioms lift_enumeration
end Positive.Whole
end
