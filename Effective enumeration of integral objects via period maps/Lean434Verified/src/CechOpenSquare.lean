import CechChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 1800000

theorem pullback_over_open {T X Y B S P : Scheme.{u}} (j : B ⟶ S) [Mono j]
    {l : P ⟶ X} {r : P ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B}
    (h : IsPullback l r (f ≫ j) (g ≫ j)) :
    l ≫ f = r ≫ g ∧ ∀ (x : T ⟶ X) (y : T ⟶ Y), x ≫ f = y ≫ g →
      ∃! k : T ⟶ P, k ≫ l = x ∧ k ≫ r = y := by
  constructor
  · apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc, h.w]
  intro x y he
  have hc : x ≫ f ≫ j = y ≫ g ≫ j := by
    rw [← Category.assoc, he, Category.assoc]
  refine ⟨h.lift x y hc, ⟨h.lift_fst _ _ _, h.lift_snd _ _ _⟩, ?_⟩
  rintro k ⟨hl, hr⟩
  apply h.hom_ext
  · rw [h.lift_fst, hl]
  · rw [h.lift_snd, hr]

end
end Bridge434.Cech
