import Mathlib.AlgebraicGeometry.Geometrically.Integral
import PositivePullAmple
import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup
import PositiveCutsTarget
import PositiveWordEnumerate
import EquationCut
import CechOpenPlace

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta

namespace Q478.External
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 3200000

/-- Section 2 in the equation-code interface. Projectivity is witnessed
    by `e`, so callers do not need a separate properness instance. -/
def EmbeddingCut (g : Coeff × EqProjective →. Poly) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ sp K)
    [Smooth π] [IsIntegral X],
  ∀ (H : X.Line), H.IsAmple → ∀ (m : ℕ), 0 < m →
  ∀ s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤), s ≠ 0 →
  ∀ (e : ProjectiveEmbedding π) (α : K) (c : Coeff) (q : EqProjective),
  c.Represents α → q.Encodes α e → 0 < topologicalKrullDim X →
    ∃ p ∈ g (c,q), (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
    (∀ y : sp K ⟶ X, y ≫ π = 𝟙 _ →
      supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z) ∧
    ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F),
      e.HasCoordinates x u →
      (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0)

/-- The very same partial function supplies the geometric cut and the
    normalized-vector exclusion consumed by the enumeration procedure. -/
theorem equation_cut_of_embedding :
    ∃ g, Partrec g ∧ EmbeddingCut g ∧ CutsTarget g ∧ Positive.Excludes g := by
  obtain ⟨g, hg, cut⟩ := equation_cut_effective
  have hc : EmbeddingCut g := by
    intro K _ _ X π _ _ H ha m hm s hs e α c q hα hq hd
    have : IsProper π := isProper_of_projective e.projective
    exact cut K X π H ha m hm s hs e α c q hα hq hd
  have ht : CutsTarget g := by
    intro K _ _ X π _ _ _ H ha m hm s hs e α c q hα hq hd
    obtain ⟨p, hp, deg, Z, hZ, ne, rat, ev⟩ := hc K X π H ha m hm s hs e α c q hα hq hd
    refine ⟨p, hp, deg, Z, hZ, ne, rat, ev, ?_⟩
    intro F _ _ u hu i hi hz
    exact positive_vector_cut hq rat ev u hu i hi hz
  exact ⟨g, hg, hc, ht, cuts_exclude ht⟩

open Bridge434.Jac

/-- Hypothesis 2.1 with the hyperplane bundle of the supplied embedding.
    Only `(c,q)` reaches the algorithm. The hypotheses ensure termination. -/
theorem equation_cut_hyperplane :
    ∃ g : Coeff × EqProjective →. Poly, Partrec g ∧ CutsTarget g ∧ Positive.Excludes g ∧
      ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ sp K)
        [Smooth π] [GeometricallyIntegral π] (e : ProjectiveEmbedding π),
      ∀ (m : ℕ), 0 < m →
      ∀ s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / pullLine e), ⊤), s ≠ 0 →
      ∀ (α : K) (c : Coeff) (q : EqProjective),
      c.Represents α → q.Encodes α e → 0 < topologicalKrullDim X →
        ∃ p ∈ g (c,q), (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
        ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        (∀ y : sp K ⟶ X, y ≫ π = 𝟙 _ →
          supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z) ∧
        ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F),
          e.HasCoordinates x u →
          (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0) := by
  obtain ⟨g, hg, hc, ht, hex⟩ := equation_cut_of_embedding
  refine ⟨g, hg, ht, hex, ?_⟩
  intro K _ _ X π _ _ e m hm s hs α c q hα hq hd
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact hc K X π (pullLine e) (Positive.pullLine_ample e) m hm s hs e α c q hα hq hd

#print axioms equation_cut_hyperplane
#print axioms equation_cut_of_embedding
end Q478.External

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped TensorProduct
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- A map from the spectrum of a field supplies a point of the open.
    A list consisting entirely of zeroes would define the empty open. -/
theorem nonzero_generator_of_base_map {K : IntermediateField ℚ ℂ} [NumberField K]
    {s : List (𝓞 K)} (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme) :
    ∃ a ∈ s, a ≠ 0 := by
  have h : Nonempty (placeOpen K s).toScheme :=
    ⟨b (⟨⊥, inferInstance⟩ : PrimeSpectrum K)⟩
  rw [Scheme.Opens.nonempty_iff] at h
  obtain ⟨x, hx⟩ := h
  change (x : PrimeSpectrum (𝓞 K)) ∉
    PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ s} at hx
  rw [PrimeSpectrum.mem_zeroLocus] at hx
  by_contra hall
  apply hx
  intro a ha
  have hz : a = 0 := Classical.byContradiction fun hn => hall ⟨a, ha, hn⟩
  rw [hz]
  exact (x : PrimeSpectrum (𝓞 K)).asIdeal.zero_mem

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta

/-- Same effective input and output as `can_word_enumeration`, with the
    nonzero-generator premise discharged by the given base map. -/
theorem can_word_enumeration_of_base_map :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : WordStep D), SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ ∀ i, Batch.Correct b (z (g i).val) (L i))
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_word_enumeration
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb v p q hv hp hq r Q he hQ progress
  eff_apply run K s d w k D U A B T b hi hb (nonzero_generator_of_base_map b)
    v p q hv hp hq r Q he progress
  all_goals eff

#print axioms nonzero_generator_of_base_map
#print axioms can_word_enumeration_of_base_map
#print axioms Q478.External.equation_cut_effective
#print axioms Q478.External.equation_cut_vectors
#print axioms Q478.External.exists_cuts_target
#print axioms Positive.can_dominant_enumeration
#print axioms Positive.can_word_enumeration
end
end Positive
