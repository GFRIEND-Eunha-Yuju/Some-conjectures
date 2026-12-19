import PeriodDomainInput
import PolarizedCodes
import PlaceRaw

/-! # A single partial recursive search with a real period-domain witness

The period data, the choice of the stack presented by the input, and the
section estimates are universally quantified *after* the choice of program.
They are used to certify its answer on the given finite arithmetic input.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open scoped TensorProduct
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Active
variable {S : Scheme.{0}} {D : Atlas S} {J : ComplexAtlas D}

/-- Definition 1.2 over one fixed fibre. The period domain fixes the weight,
real polarization and all Hodge numbers. The index type is arbitrary. -/
structure RealLocalLift (J : ComplexAtlas D) where
  W : Type
  [addW : AddCommGroup W]
  [modW : Module ℝ W]
  V : Type
  [normV : NormedAddCommGroup V]
  [modV : NormedSpace ℂ V]
  [finV : FiniteDimensional ℂ V]
  b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V
  datum : PeriodDomainInput.Data W
  Γ : Subgroup (W ≃ₗ[ℝ] W)
  [count : Countable Γ]
  pres : Γ ≤ realIsometries datum.Q
  charts : PeriodDomainInput.Data.Lifts.{i} datum b Γ pres J.reduced

namespace RealLocalLift
attribute [local instance] addW modW normV modV finV count

def cover (L : RealLocalLift J) : PolarizedCover J :=
  PeriodDomainInput.Data.Lifts.toPolarizedCover (J := J) L.charts

end RealLocalLift
end Positive.Active

namespace Positive.Output.PlaceRaw
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceCodes Active

/-- Conditional form of Theorem 5.1 for a finite input and a standard
partial recursive function. `L.cover.Estimate` records the remaining
geometric assertion, separately from the local lifting condition `L`. -/
theorem partrec_period :
  ∃ f : Input →. List Word, Partrec f ∧
  ∀ (c : Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : Represents c K rows v p q E unitCode invCode)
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
      letI := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
      ∀ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (affineMap K ℂ ≫ h.generic)),
        L.cover.Estimate → ∃ l ∈ f c, ExactList T t.present h.generic l := by
  obtain ⟨f,hf,ok⟩ := partrec_enumerate.{u,v}
  refine ⟨f,hf,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  let := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
  intro L est
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress := normalStep_of_estimate T (affineMap K ℂ ≫ h.generic) ⟨L.cover,est⟩
  exact ok c _ (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE progress)

#print axioms partrec_period
end Positive.Output.PlaceRaw
end
