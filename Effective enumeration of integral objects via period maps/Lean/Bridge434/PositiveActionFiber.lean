import PositiveArrowAction
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem action_fiber {S B C X Y X' Y' : Scheme.{0}} {D : Atlas S}
    {f : C ⟶ B} {π : X ⟶ B} {ρ : Y ⟶ B}
    {u : X' ⟶ X} {v : Y' ⟶ Y} {π' : X' ⟶ C} {ρ' : Y' ⟶ C}
    (sx : IsPullback u π' π f) (sy : IsPullback v ρ' ρ f)
    (a : X ⟶ D.U) (g : X ⟶ Y)
    (h : pullback D.t a ⟶ X)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hπ : h ≫ π = pullback.snd D.t a ≫ π)
    (hh : h ≫ g = pullback.snd D.t a ≫ g)
    (g' : X' ⟶ Y') (hgv : g' ≫ v = u ≫ g) (hgρ : g' ≫ ρ' = π') :
    ∃ h' : pullback D.t (u ≫ a) ⟶ X',
      h' ≫ u ≫ a = pullback.fst D.t (u ≫ a) ≫ D.s ∧
      h' ≫ π' = pullback.snd D.t (u ≫ a) ≫ π' ∧
      h' ≫ g' = pullback.snd D.t (u ≫ a) ≫ g' := by
  let l := pullback.fst D.t (u ≫ a)
  let r := pullback.snd D.t (u ≫ a)
  have w : l ≫ D.t = (r ≫ u) ≫ a := by rw [Category.assoc]; exact pullback.condition
  let k := pullback.lift l (r ≫ u) w
  have k₁ : k ≫ pullback.fst D.t a = l := pullback.lift_fst ..
  have k₂ : k ≫ pullback.snd D.t a = r ≫ u := pullback.lift_snd ..
  have hw : (k ≫ h) ≫ π = (r ≫ π') ≫ f := by
    rw [Category.assoc,hπ,← Category.assoc,k₂,Category.assoc,sx.w,Category.assoc]
  let h' := sx.lift (k ≫ h) (r ≫ π') hw
  have hu : h' ≫ u = k ≫ h := sx.lift_fst ..
  have ht : h' ≫ π' = r ≫ π' := sx.lift_snd ..
  refine ⟨h', ?_, ht, sy.hom_ext ?_ ?_⟩
  · rw [← Category.assoc,hu,Category.assoc,ha,← Category.assoc,k₁]
  · rw [Category.assoc,Category.assoc,hgv,← Category.assoc,hu,Category.assoc,hh,
      ← Category.assoc,k₂,Category.assoc]
  · rw [Category.assoc,Category.assoc,hgρ,ht]

#print axioms action_fiber
end Positive
