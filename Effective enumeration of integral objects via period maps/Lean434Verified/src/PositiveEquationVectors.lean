import PositiveVectorCut
import EquationInput
import JacSmooth

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3200000

/-- One partial recursive algorithm takes the minimal polynomial of a primitive
element and set-theoretic projective equations. The geometric hypotheses
guarantee termination. Only the input codes are passed to the algorithm. -/
theorem equation_cut_vectors :
    ∃ g : Coeff × EqProjective →. Poly, Partrec g ∧
      ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ sp K)
        [IsProper π] [Smooth π] [IsIntegral X],
      ∀ (H : X.Line), H.IsAmple → ∀ (m : ℕ), 0 < m →
      ∀ s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤), s ≠ 0 →
      ∀ (e : ProjectiveEmbedding π) (α : K) (c : Coeff) (q : EqProjective),
      c.Represents α → q.Encodes α e → 0 < topologicalKrullDim X →
        ∃ p ∈ g (c,q), (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
        ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        (∀ y : sp K ⟶ X, y ≫ π = 𝟙 _ →
          supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z) ∧
        (∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F),
          e.HasCoordinates x u →
          (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0)) ∧
        ∀ {F : Type} [Field F] [Algebra K F] (u : Fin e.n → F),
          (∀ i, u i ∈ Set.range (algebraMap K F)) →
          ∀ i, u i = 1 → (∀ r ∈ q.2, r.eval (algebraMap K F α) (List.ofFn u) = 0) →
          p.eval (algebraMap K F α) (List.ofFn u) = 0 := by
  obtain ⟨g,hg,he⟩ := equation_cut_effective
  refine ⟨g,hg,?_⟩
  intro K _ _ X π _ _ _ H ha m hm s hs e α c q hc hq hd
  obtain ⟨p,hp,hh,Z,hZ,hn,hr,ht⟩ := he K X π H ha m hm s hs e α c q hc hq hd
  refine ⟨p,hp,hh,Z,hZ,hn,hr,ht,?_⟩
  intro F _ _ u hu i hi hz
  exact positive_vector_cut hq hr ht u hu i hi hz

#print axioms equation_cut_vectors
end Q478.External
