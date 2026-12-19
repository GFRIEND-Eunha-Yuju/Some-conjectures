import PeriodSearch
import TheoremSixApplication

/-! # A common finite-input program for the two lifting criteria

The branch is used only to prove termination and correctness. The program
gets neither a branch tag nor geometric data. In particular the same list
works for simultaneous interpretations of its input in different stacks.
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
namespace Positive.Output.PlaceRaw
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceCodes Active

/-- Input semantics shared by the two applications. The only data the program
reads is `c`. The condition on the complex fibre is a proposition. -/
def Covers (f : Input →. List Word)
    (condition : ∀ {D : Atlas (Sp ℂ)}, ComplexAtlas D → Prop) : Prop :=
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
      condition (RelativeDiagonal.J₀ D (affineMap K ℂ ≫ h.generic)) →
        ∃ l ∈ f c, ExactList T t.present h.generic l

/-- Both proofs use the finitary input of §1.1 with the same output coding. -/
theorem partrec_both :
    ∃ f : Input →. List Word, Partrec f ∧
      Covers.{u,v} f (fun J => (∃ L : RealLocalLift.{i} J, L.cover.Estimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_enumerate.{u,v}
  refine ⟨f,hf,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  let := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
  intro route
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) := by
    rcases route with ⟨L,est⟩ | resolved
    · exact normalStep_of_estimate T _ ⟨L.cover,est⟩
    · exact TheoremSix.normal_step T _ openQuotients resolved
  exact ok c _ (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE progress)

/-- No uniform choice of a geometric route is needed across interpretations. -/
theorem simultaneous {f : Input →. List Word} {c : Input} {R P : List Word → Prop}
    (hR : ∃ l ∈ f c, R l) (hP : ∃ l ∈ f c, P l) :
    ∃! l, l ∈ f c ∧ R l ∧ P l := by
  obtain ⟨l,hl,r⟩ := hR
  obtain ⟨k,hk,p⟩ := hP
  have eq := Part.mem_unique hk hl
  exact ⟨l,⟨hl,r,eq ▸ p⟩, fun _ h => Part.mem_unique h.1 hl⟩

#print axioms partrec_both
#print axioms simultaneous
end Positive.Output.PlaceRaw
end
