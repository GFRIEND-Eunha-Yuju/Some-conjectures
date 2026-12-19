import PositiveSpreadProperties

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Positive
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

private theorem special_snd_iso {X N Z X' N' Z' : Scheme.{0}}
    {f : X ⟶ Z} {p : N ⟶ Z} {f' : X' ⟶ Z'} {p' : N' ⟶ Z'}
    {x : X' ⟶ X} {n : N' ⟶ N} {z : Z' ⟶ Z}
    (hp : IsPullback n p' p z) (hf : f' ≫ z = x ≫ f)
    (hi : IsIso (pullback.snd p f)) : IsIso (pullback.snd p' f') := by
  have outer := (IsPullback.of_hasPullback p' f').paste_horiz hp
  rw [hf] at outer
  let a := pullback.lift (pullback.fst p' f' ≫ n) (pullback.snd p' f' ≫ x) outer.w
  have sq : IsPullback a (pullback.snd p' f') (pullback.snd p f) x := by
    refine IsPullback.of_right ?_ (show a ≫ pullback.snd p f = _ from
      pullback.lift_snd (pullback.fst p' f' ≫ n) (pullback.snd p' f' ≫ x) outer.w) (IsPullback.of_hasPullback p f)
    unfold a
    rw [pullback.lift_fst]
    exact outer
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) sq hi

theorem special_chain {B C : Scheme.{0}} {z : C ⟶ B}
    {X V N Z Y : SFT B} {X' V' N' Z' Y' : SFT C}
    {j : X ⟶ V} {q : V ⟶ N} {p : N ⟶ Z} {g : X ⟶ Y}
    (h : CoverProperties j q p g)
    (x : SFT.Cart z X' X) (v : SFT.Cart z V' V) (n : SFT.Cart z N' N)
    (a : SFT.Cart z Z' Z) (y : SFT.Cart z Y' Y) :
    CoverProperties (x.liftMap v j) (v.liftMap n q) (n.liftMap a p) (x.liftMap y g) := by
  obtain ⟨hj,hq,he,hp,hf,hi,hs,hr⟩ := h
  have cj := x.comm_liftMap v j
  have cq := v.comm_liftMap n q
  have cp := n.comm_liftMap a p
  have cf := cj.comp (cq.comp cp)
  exact ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) cj.pb hj,
    MorphismProperty.of_isPullback (P := @IsFinite) cq.pb hq,
    MorphismProperty.of_isPullback (P := @Etale) cq.pb he,
    MorphismProperty.of_isPullback (P := @IsFinite) cp.pb hp,
    MorphismProperty.of_isPullback (P := @Etale) cf.pb hf,
    special_snd_iso cp.pb cf.eq hi,
    MorphismProperty.of_isPullback (P := @Smooth) y.pb hs,
    MorphismProperty.of_isPullback (P := @IsProjective) y.pb hr⟩

#print axioms special_chain
end Positive
