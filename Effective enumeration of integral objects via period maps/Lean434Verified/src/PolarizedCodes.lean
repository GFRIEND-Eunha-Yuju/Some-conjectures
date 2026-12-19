import OrbitQuotients
import RelativeEnumeration
import PlaceCodes

/-! # Encoded output from one polarized cover and the section bounds

The algebraic quotient window is constructed in `openQuotients`. Neither it
nor a lift nor any analytic data are supplied to the search procedure.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
noncomputable section
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active

/-- The remaining hypothesis is on one reduced complex fibre. -/
theorem normalStep_of_estimate {S : Scheme.{0}} [S.IsSeparated]
    {D : Atlas S} [GroupoidLaws D] {U A B : Type} [CommRing U] [CommRing A]
    [CommRing B] [Algebra U A] {d w k : ℕ} (T : Chart D U A B d w k) (σ : Sp ℂ ⟶ S)
    (lifts : letI := ChartFiniteType.pullback_sft T σ
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D σ), P.Estimate) :
    PlaceFiber.NormalStepAt D σ :=
  normalStep_of_polarized T σ openQuotients lifts

#print axioms normalStep_of_estimate
end Positive.Active

namespace Positive.Output.PlaceCodes
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation Active
universe u v

/-- The result is one natural number. Its standard decoding consists entirely
of finite coordinates and descent arrows. -/
theorem can_enumerate_polarized_codes :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code,
      INPUT q : Fin k → ZeroJoin.Code, INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      INPUT unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K), INPUT invCode : Fin d → ZeroJoin.Code,
      ALL (S : Finset (FinPlace K)) (h : Presents S rows)
        (D : Atlas (placeOpen K (products rows)).toScheme)
        (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (T : Chart D U A B d w k),
      letI := coefficients T
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ALL (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
        (_ : letI := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D (affineMap K ℂ ≫ h.generic)), P.Estimate),
      FIND n : ℕ, ∃ l : List Word, Encodable.decode n = some l ∧
        ExactList T t.present h.generic l) := by
  have run := can_enumerate_codes.{u,v}
  eff_intro K _ hK rows d w k r v p q E unitCode invCode S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  eff_intro hq hE lifts
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress := normalStep_of_estimate T (affineMap K ℂ ≫ h.generic) lifts
  eff_obtain l hl := run K rows d w k r v p q E unitCode invCode
    S h D F t U A B T hv H hq hE progress
  all_goals try eff
  eff_use Encodable.encode l
  · eff_apply eff_serialize l
    eff
  exact ⟨l,Encodable.encodek l,hl⟩

#print axioms can_enumerate_polarized_codes
end Positive.Output.PlaceCodes
end
