import EtaleArrowCard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q478.External

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem finite_arrow_uniform {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] (i : Spec (CommRingCat.of R) ⟶ Y) :
    ∃ n : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra R Ω] (ι : Type)
      (x : ι → (Spec (CommRingCat.of Ω) ⟶ X)), Function.Injective x →
      (∀ t, x t ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ i) →
      Finite ι ∧ Nat.card ι ≤ n := by
  let E := (pullback f i).isoSpec.symm
  let A := Γ(pullback f i, ⊤)
  let φ := Spec.preimage (E.hom ≫ pullback.snd f i)
  have he : Spec.map φ = E.hom ≫ pullback.snd f i := Spec.map_preimage _
  letI : Algebra R A := φ.hom.toAlgebra
  haveI : Module.Finite R A := by
    have hf : IsFinite (Spec.map φ) := by rw [he]; infer_instance
    exact (IsFinite.SpecMap_iff φ).mp hf
  obtain ⟨n, e, h⟩ := Module.Finite.exists_fin (R := R) (M := A)
  have sq : IsPullback (E.hom ≫ pullback.fst f i) (Spec.map φ) f i := by
    rw [he]
    exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition,
      Category.assoc]⟩ E rfl rfl
  refine ⟨n, ?_⟩
  intro Ω _ _ ι x hi hx
  exact arrow_card_of_pullback (R := R) (A := A) e h sq x hi hx

#print axioms finite_arrow_uniform
end Q478.External
