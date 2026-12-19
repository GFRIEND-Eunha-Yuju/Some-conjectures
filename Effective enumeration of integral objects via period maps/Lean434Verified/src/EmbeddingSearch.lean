import EmbeddingCover
import PlaceDeep

/-! # One search for all complex places (Definition 1.2)

The input code represents an arithmetic chart, not a complex embedding.
Only *after* the program and the interpretation are fixed do we ask for
one good embedding. We transport the resulting algebraic certificate, not
the transcendental period data. The sheet estimate remains explicit.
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
namespace Positive.Output.PlaceDeep
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax
open Active Positive.PathGeneration

/-- Uniformity includes independence of the complex embedding, the stack,
the period domain and the choice of local lift charts. -/
def CoversSomeEmbedding (g : Input →. Reply)
    (condition : ∀ {D : Atlas (Sp ℂ)}, ComplexAtlas D → Prop) : Prop :=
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
      (∃ ρ : K →+* ℂ,
        letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        condition (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) →
      ∃ l, g c = Part.some (some l) ∧ ExactList T t.present h.generic l ∧
        Normal l ∧ count (answers g) c = Part.some l.length

/-- The two geometric routes use the same program. The embedding is
existential on the geometric side only; input and output codes are unaltered. -/
theorem partrec_some_embedding :
    ∃ g : Input →. Reply, Partrec g ∧
      (∀ c, g c = Part.some none ↔ ¬ Decodes c) ∧
      CoversSomeEmbedding.{u,v} g (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SheetEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨g,hg,reject,answer,_⟩ := partrec_deep_prepared.{u,v,i}
  refine ⟨g,hg,reject,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,route⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (Sp.map ρ ≫ h.generic) := by
    rcases route with ⟨L,est⟩ | resolved
    · exact normalStep_of_sheet_estimate T _ ⟨L.cover,est⟩
    · exact TheoremSix.normal_step T _ openQuotients resolved
  exact answer c _ (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE (PlaceFiber.normal_of_embedding K h.generic ρ progress))

#print axioms partrec_some_embedding
end Positive.Output.PlaceDeep
end
