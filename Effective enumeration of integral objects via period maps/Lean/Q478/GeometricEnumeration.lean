import Q478.GeometricCut
import Q478.Enumeration

namespace Q478
open TopologicalSpace

/-- Uniformity is over all semantic interpretations of the same checker.
The open to be removed is forced by the exceptional sets and the maps. -/
theorem enumerate_geometric {S B : Type} [Primcodable S] [Primcodable B]
    (check : S → ℕ → Option (List B ⊕ S)) (hc : Computable₂ check) :
    ∃ f : S → Part (List B), Partrec f ∧
      ∀ (X : Type) [TopologicalSpace X] [NoetherianSpace X]
        (G : Type) [Group G] [MulAction G X],
        (∀ g : G, Continuous (fun x : X => g • x)) →
        ∀ (target : Set X) (eligible : B → Prop) (rep : S → Closeds X → Prop),
        (∀ s Z, rep s Z → target ⊆ Z → ∃ n r, check s n = some r) →
        (∀ s Z n a, rep s Z → target ⊆ Z → check s n = some (.inl a) →
          ∃ d : Terminal B eligible, a = d.output) →
        (∀ s Z n t, rep s Z → target ⊆ Z → check s n = some (.inr t) →
          ∃ c : CutData Z target, ∀ U : Set X,
            (Subtype.val : Z → X) ⁻¹' U = c.removed →
            ∀ W : Closeds X, (W : Set X) = (Z : Set X) \ Desc.conjugateOpen G U → rep t W) →
        (∀ g : G, ∀ x ∈ target, g • x ∈ target) →
        ∀ s, rep s ⊤ → ∃ a ∈ f s, a.Nodup ∧ ∀ y, y ∈ a ↔ eligible y := by
  obtain ⟨f, hf, proof⟩ := enumerate_from_checker check hc
  refine ⟨f, hf, ?_⟩
  intro X top noeth G grp act cont target eligible rep found last progress
  apply proof X G cont target eligible rep found last
  intro s Z n t hs ht e
  obtain ⟨c, hc⟩ := progress s Z n t hs ht e
  obtain ⟨U, ho, hn, hd, he⟩ := c.sound ht
  exact ⟨U, ho, hn, hd, hc U he⟩

end Q478

