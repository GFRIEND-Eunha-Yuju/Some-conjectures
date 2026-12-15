import PositiveSpreadProperties

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Positive
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem shrink_snd_iso {X X' N Z : Scheme.{0}} (r : X' ⟶ X)
    {p : N ⟶ Z} {f : X ⟶ Z} (hi : IsIso (pullback.snd p f)) :
    IsIso (pullback.snd p (r ≫ f)) := by
  have outer := IsPullback.of_hasPullback p (r ≫ f)
  have hw : pullback.fst p (r ≫ f) ≫ p = (pullback.snd p (r ≫ f) ≫ r) ≫ f := by
    rw [Category.assoc, outer.w]
  let a := pullback.lift _ _ hw
  have sq : IsPullback a (pullback.snd p (r ≫ f)) (pullback.snd p f) r := by
    refine IsPullback.of_right ?_ (show a ≫ pullback.snd p f = _ from
      pullback.lift_snd _ _ hw) (IsPullback.of_hasPullback p f)
    unfold a
    rw [pullback.lift_fst]
    exact outer
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) sq hi

theorem shrink_chain {B : Scheme.{0}} {X X' V N Z Y Y' : SFT B}
    {j : X ⟶ V} {q : V ⟶ N} {p : N ⟶ Z} {g : X ⟶ Y}
    (h : CoverProperties j q p g) (r : X' ⟶ X) [IsOpenImmersion r.hom]
    (g' : X' ⟶ Y') [Smooth Y'.π] [IsProjective Y'.π] :
    CoverProperties (r ≫ j) q p g' := by
  obtain ⟨hj,hq,he,hp,hf,hi,_,_⟩ := h
  refine ⟨?_,hq,he,hp,?_,?_,inferInstance,inferInstance⟩
  · change IsOpenImmersion (r.hom ≫ j.hom)
    infer_instance
  · rw [Category.assoc]
    change Etale (r.hom ≫ (j ≫ q ≫ p).hom)
    infer_instance
  · have aux (f : X' ⟶ Z) (e : f = r ≫ j ≫ q ≫ p) : IsIso (pullback.snd p.hom f.hom) := by
      subst f
      exact shrink_snd_iso r.hom hi
    exact aux _ (Category.assoc _ _ _)

end Positive

