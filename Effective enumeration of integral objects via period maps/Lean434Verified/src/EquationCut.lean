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
theorem equation_cut_effective :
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
        ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F),
          e.HasCoordinates x u →
          (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0) := by
  obtain ⟨f, hf, h⟩ := equation_input
  obtain ⟨g, hg, hg'⟩ := volume_cut_effective
  refine ⟨fun t => g (f t), hg.comp hf, ?_⟩
  intro K _ _ X π _ _ _ H ha m hm s hs e α c q hc hq hd
  obtain ⟨n, hn⟩ := exists_smoothN π
  obtain ⟨he, heq, hv⟩ := h hn e α c q hc hq
  exact hg' K X π H ha m hm s hs e α (f (c,q)) (he.symm ▸ hc) (heq.symm ▸ hq) hv hd

#print axioms equation_cut_effective

end Q478.External
