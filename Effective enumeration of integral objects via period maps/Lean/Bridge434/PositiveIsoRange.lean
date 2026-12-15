import Mathlib

open AlgebraicGeometry CategoryTheory Limits
namespace Positive
universe u
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem iso_range {X N Z : Scheme.{u}} (f : X ⟶ Z) [Etale f] (p : N ⟶ Z)
    (hi : IsIso (pullback.snd p f)) :
    ∃ U : Z.Opens, Set.range f ⊆ (U : Set Z) ∧ IsIso (p ∣_ U) := by
  let U : Z.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
  have hr : Set.range f ⊆ Set.range U.ι := by
    rw [U.range_ι]
    exact Set.Subset.rfl
  let u := IsOpenImmersion.lift U.ι f hr
  have he : u ≫ U.ι = f := IsOpenImmersion.lift_fac .. 
  have hu : Surjective u := by
    constructor
    intro y
    obtain ⟨x,hx⟩ := (show y.val ∈ Set.range f from y.property)
    refine ⟨x,U.ι.isOpenEmbedding.injective ?_⟩
    change (u ≫ U.ι) x = y.val
    rw [he,hx]
  have hcomp : Etale (u ≫ U.ι) := by rw [he]; infer_instance
  have het : Etale u := Etale.of_comp u U.ι
  have T := isPullback_morphismRestrict p U
  have w : (pullback.snd p f ≫ u) ≫ U.ι = pullback.fst p f ≫ p := by
    rw [Category.assoc,he,pullback.condition]
  let a := T.lift (pullback.snd p f ≫ u) (pullback.fst p f) w
  have sq : IsPullback (pullback.snd p f) a u (p ∣_ U) := by
    refine IsPullback.of_bot (t := T) ?_ (T.lift_fst _ _ w).symm
    unfold a
    rw [T.lift_snd, he]
    exact (IsPullback.of_hasPullback p f).flip
  refine ⟨U,Set.Subset.rfl,?_⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms _)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq
    ⟨⟨hu,inferInstance⟩,inferInstance⟩ hi

end Positive
