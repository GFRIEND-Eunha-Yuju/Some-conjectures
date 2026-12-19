import PlaceBoundary

/-!
# Objectwise, embedding-independent form of Theorem 5.1

Only the algebraic normalization step is transported between embeddings.  The
program reads the finite arithmetic code, and the positions of its answer
classify integral models up to isomorphism of their generic fibres.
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
namespace Positive.Output.PlaceBoundary
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

/-- One good embedding, with a possibly different big completion on each
patch, suffices for the algebraic step at every embedding. The resulting
list has a unique indexing map from actual integral models, onto all its
positions and identifying exactly the generically isomorphic models.
No computability claim is made for the semantic indexing map. -/
theorem theorem_5_1_objectwise :
  Partrec program.{u,v} ∧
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
        ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)),
          BigOnSome L.cover) →
      (∀ σ : K →+* ℂ, PlaceFiber.NormalStepAt D (Sp.map σ ≫ h.generic)) ∧
      ∃! l, Answer program.{u,v} c T t.present h.generic l ∧
        ∃! slot : Value F (root (placeOpen K (products rows)).toScheme) → Fin l.length,
          Function.Surjective slot ∧
          (∀ X, Denotes T t.present h.generic (l.get (slot X)) ((restrictStack F h.generic).obj X)) ∧
          ∀ X Z, slot X = slot Z ↔
            Nonempty ((restrictStack F h.generic).obj X ≅ (restrictStack F h.generic).obj Z) := by
  refine ⟨partrec_program,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,L,big⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have step := PlaceFiber.normal_of_embedding K h.generic ρ
    (normalStep_of_big_boundary T _ ⟨L.cover,big⟩)
  constructor
  · intro σ
    obtain ⟨e,he⟩ := PlaceFiber.extend_complex K σ
    apply PlaceFiber.normal_unconjugate e.symm
    rw [← he, Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc]
    exact step
  obtain ⟨l,hl,exactL⟩ := program_correct.{u,v} c _
    (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE step)
  obtain ⟨m,a,uniq⟩ := answer_of_exact hl exactL
  refine ⟨m,⟨a,?_⟩,fun n hn => uniq n hn.1⟩
  have once (X : Value F (root (placeOpen K (products rows)).toScheme)) :=
    (a.once ((restrictStack F h.generic).obj X)).mp ⟨X,⟨Iso.refl _⟩⟩
  choose slot hslot using fun X => (once X).exists
  refine ⟨slot,⟨?_,hslot,fun X Z => a.separates _ _ _ _ (hslot X) (hslot Z)⟩,?_⟩
  · obtain ⟨model,incidence,_⟩ := a.models
    intro j
    exact ⟨model j,(once (model j)).unique (hslot _) ((incidence j _).mpr ⟨Iso.refl _⟩)⟩
  · intro f hf
    exact funext fun X => (once X).unique (hf.2.1 X) (hslot X)

#print axioms theorem_5_1_objectwise
end Positive.Output.PlaceBoundary
end
