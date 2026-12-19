import TestWeak60Period
import TestPower60Enumeration

/-! Theorem 6.1 with an arbitrary proper birational resolution. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Q478.Weak60
open Positive.TheoremSix Positive.TheoremSix.Descent56
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut Isolated.Normal50
open Positive.Point57 Q478.Discrepancy56 OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Geo


/-- Same arithmetic input as `EnumeratesAfterResolution`, changing only the resolution witness. -/
def EnumeratesWeak (g : PlaceRaw.Input →. Reply)
    (test : ∀ {R : Atlas (Sp ℂ)}, ComplexAtlas R → Prop) : Prop :=
  ∀ (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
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
        let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)
        WeakPeriod J ∧ test J) → ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

/-- No choice of new machine, code, chart, embedding or singularity test. -/
theorem of_enumerates {g : PlaceRaw.Input →. Reply}
    {test : ∀ {R : Atlas (Sp ℂ)}, ComplexAtlas R → Prop}
    (hg : EnumeratesAfterResolution.{u,v} g test) : EnumeratesWeak.{u,v} g test := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,hp,ht⟩ := lift
  have := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U := ChartFiniteType.fiber_affine T (Sp.map ρ ≫ h.generic)
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    ⟨ρ,hp.toSeven,ht⟩

theorem theorem_6_1_weak (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWeak.{u,v} g isolatedOrKlt := by
  obtain ⟨g,hg,hc,he⟩ := Positive.TheoremSix.Descent56.theorem_6_1.{u,v} h
  exact ⟨g,hg,hc,of_enumerates he⟩

#check @of_enumerates
#check @theorem_6_1_weak
#print axioms of_enumerates
#print axioms theorem_6_1_weak
end Q478.Weak60
end
