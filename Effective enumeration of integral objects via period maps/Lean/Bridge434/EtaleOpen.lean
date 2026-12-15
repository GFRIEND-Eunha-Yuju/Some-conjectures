import EtaleUniform

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q478.External

set_option maxHeartbeats 500000

theorem finite_arrow_affine_open {X Y V : Scheme.{0}} [IsAffine V] (f : X ⟶ Y)
    [IsFinite f] (i : V ⟶ Y) [IsOpenImmersion i] :
    ∃ n : ℕ, ∀ (Ω : Type) [Field Ω] (y : Spec (CommRingCat.of Ω) ⟶ Y)
      (ι : Type) (x : ι → (Spec (CommRingCat.of Ω) ⟶ X)), Function.Injective x →
      (∀ t, x t ≫ f = y) → Set.range y ⊆ Set.range i → Finite ι ∧ Nat.card ι ≤ n := by
  obtain ⟨n, hn⟩ := finite_arrow_uniform (R := Γ(V, ⊤)) f (V.isoSpec.inv ≫ i)
  refine ⟨n, ?_⟩
  intro Ω _ y ι x hi hx hr
  let p := IsOpenImmersion.lift i y hr ≫ V.isoSpec.hom
  let φ := Spec.preimage p
  letI : Algebra Γ(V, ⊤) Ω := φ.hom.toAlgebra
  have hp : Spec.map φ ≫ V.isoSpec.inv ≫ i = y := by
    rw [show Spec.map φ = p from Spec.map_preimage _]
    dsimp only [p]
    rw [Category.assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  exact hn Ω ι x hi (fun t => (hx t).trans hp.symm)

#print axioms finite_arrow_affine_open
end Q478.External
