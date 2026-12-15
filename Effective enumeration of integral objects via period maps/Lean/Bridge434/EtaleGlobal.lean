import EtaleOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q478.External

set_option maxHeartbeats 500000

theorem finite_arrow_cover {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (U : Y.OpenCover) [Fintype U.I₀] [∀ j, IsAffine (U.X j)] :
    ∃ n : ℕ, ∀ (Ω : Type) [Field Ω] (y : Spec (CommRingCat.of Ω) ⟶ Y)
      (ι : Type) (x : ι → (Spec (CommRingCat.of Ω) ⟶ X)), Function.Injective x →
      (∀ t, x t ≫ f = y) → Finite ι ∧ Nat.card ι ≤ n := by
  classical
  choose N hN using fun j => finite_arrow_affine_open f (U.f j)
  refine ⟨Finset.univ.sup N, ?_⟩
  intro Ω _ y ι x hi hx
  let j := U.idx (y (IsLocalRing.closedPoint Ω))
  have hr : Set.range y ⊆ Set.range (U.f j) := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map y.continuous).mem_open
      (U.f j).opensRange.2 (U.covers _)
  obtain ⟨hf, hb⟩ := hN j Ω y ι x hi hx hr
  exact ⟨hf, hb.trans (Finset.le_sup (f := N) (Finset.mem_univ j))⟩

theorem finite_arrow_global {X Y : Scheme.{0}} [CompactSpace Y] (f : X ⟶ Y) [IsFinite f] :
    ∃ n : ℕ, ∀ (Ω : Type) [Field Ω] (y : Spec (CommRingCat.of Ω) ⟶ Y)
      (ι : Type) (x : ι → (Spec (CommRingCat.of Ω) ⟶ X)), Function.Injective x →
      (∀ t, x t ≫ f = y) → Finite ι ∧ Nat.card ι ≤ n :=
  finite_arrow_cover f Y.affineCover.finiteSubcover

#print axioms finite_arrow_global
end Q478.External
