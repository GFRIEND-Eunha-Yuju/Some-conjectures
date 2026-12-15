import PositiveActionFiber
import PositiveOpenDominant
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem action_restrict {S X Y X' Y' : Scheme.{0}} {D : Atlas S}
    {u : X' ⟶ X} {v : Y' ⟶ Y} {g' : X' ⟶ Y'} {g : X ⟶ Y}
    (sq : IsPullback u g' g v) (a : X ⟶ D.U)
    (h : pullback D.t a ⟶ X)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hh : h ≫ g = pullback.snd D.t a ≫ g) :
    ∃ h' : pullback D.t (u ≫ a) ⟶ X',
      h' ≫ u ≫ a = pullback.fst D.t (u ≫ a) ≫ D.s ∧
      h' ≫ g' = pullback.snd D.t (u ≫ a) ≫ g' := by
  have sy : IsPullback v (𝟙 Y') (𝟙 Y) v := .of_vert_isIso ⟨by simp⟩
  obtain ⟨h',h₁,h₂,_⟩ :=
    action_fiber sq sy a g h ha hh hh g' sq.w.symm (Category.comp_id _)
  exact ⟨h',h₁,h₂⟩

theorem action_component {S X Y X' Y' : Scheme.{0}} {D : Atlas S}
    {u : X' ⟶ X} {v : Y' ⟶ Y} {g' : X' ⟶ Y'} {g : X ⟶ Y}
    [IrreducibleSpace Y'] (sq : IsPullback u g' g v) (a : X ⟶ D.U)
    (h : pullback D.t a ⟶ X)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hh : h ≫ g = pullback.snd D.t a ≫ g)
    (U : Y.Opens) (hu : (U : Set Y) ⊆ Set.range g)
    (hn : ((v ⁻¹ᵁ U : Y'.Opens) : Set Y').Nonempty) :
    IsDominant g' ∧ ∃ h' : pullback D.t (u ≫ a) ⟶ X',
      h' ≫ u ≫ a = pullback.fst D.t (u ≫ a) ≫ D.s ∧
      h' ≫ g' = pullback.snd D.t (u ≫ a) ≫ g' :=
  ⟨open_dominant sq U hu hn,action_restrict sq a h ha hh⟩

#print axioms action_component
end Positive
