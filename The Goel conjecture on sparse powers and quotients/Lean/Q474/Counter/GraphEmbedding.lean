import Q474.DoubleCount

/-! A projective embedding over the ground field also embeds the graph
over an affine chart of any separated target. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q474.Counter

variable {S T X Y P : Scheme.{0}}

theorem closed_after_base_change (f : X ⟶ S) (t : T ⟶ S) (j : X ⟶ P)
    [IsClosedImmersion (prod.lift f j)] :
    IsClosedImmersion (prod.lift (pullback.snd f t) (pullback.fst f t ≫ j)) := by
  have h : IsPullback (pullback.fst f t)
      (prod.lift (pullback.snd f t) (pullback.fst f t ≫ j)) (prod.lift f j)
      (prod.map t (𝟙 P)) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · apply prod.hom_ext <;> simp [pullback.condition]
    · intro U a b ha hb
      apply pullback.hom_ext ha
      simpa using congrArg (fun l => l ≫ prod.fst) hb
    · intro U a b hab
      have h₁ : a ≫ f = (b ≫ prod.fst) ≫ t := by
        simpa using congrArg (fun l => l ≫ prod.fst) hab
      have h₂ : a ≫ j = b ≫ prod.snd := by
        simpa using congrArg (fun l => l ≫ prod.snd) hab
      refine ⟨pullback.lift a (b ≫ prod.fst) h₁, pullback.lift_fst .., ?_⟩
      apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, pullback.lift_snd]
      · rw [Category.assoc, prod.lift_snd, pullback.lift_fst_assoc, h₂]
  exact MorphismProperty.of_isPullback h inferInstance

theorem closed_graph_embedding (ρ : Y ⟶ S) [IsSeparated ρ]
    (f : X ⟶ Y) (t : T ⟶ Y) (j : X ⟶ P) [IsClosedImmersion (prod.lift (f ≫ ρ) j)] :
    IsClosedImmersion (prod.lift (pullback.snd f t) (pullback.fst f t ≫ j)) := by
  have := closed_after_base_change (f ≫ ρ) (t ≫ ρ) j
  have he : prod.lift (pullback.snd f t) (pullback.fst f t ≫ j) =
      pullback.mapDesc f t ρ ≫ prod.lift (pullback.snd (f ≫ ρ) (t ≫ ρ))
        (pullback.fst (f ≫ ρ) (t ≫ ρ) ≫ j) := by
    apply prod.hom_ext <;> simp [pullback.mapDesc, pullback.map, pullback.lift_fst_assoc,
      pullback.lift_snd, pullback.lift_fst]
  rw [he]
  infer_instance

end Q474.Counter
