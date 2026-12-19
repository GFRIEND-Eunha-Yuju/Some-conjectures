import PositiveSpecialTarget
import PositiveActionRestrict
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Bridge434.Cech
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

theorem special_action {A : Subalgebra qbar ℂ} [Algebra.FiniteType qbar A]
    {Y X V S : Scheme.{0}} {D : Atlas S} {p : Y ⟶ Sp A} [Smooth p] [IsProjective p]
    {b : X ⟶ Y} {π : X ⟶ Sp ℂ} [Smooth π] [IsIntegral X]
    (sq : IsPullback b π p (Sp.map A.val.toRingHom))
    (hd : 0 < topologicalKrullDim X) (hb : Big (canonical π))
    (g : V ⟶ Y) (U : Y.Opens) (hu : (U : Set Y).Nonempty)
    (hr : (U : Set Y) ⊆ Set.range g)
    (a : V ⟶ D.U) (h : pullback D.t a ⟶ V)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hh : h ≫ g = pullback.snd D.t a ≫ g) :
    ∃ z : Sp qbar ⟶ Sp A, z ≫ Sp.map (algebraMap qbar A) = 𝟙 _ ∧
      ∀ {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp qbar} [Smooth ρ],
      IsPullback c ρ p z →
      ∃ W : Z.Opens, IsClosedImmersion W.ι ∧ IsIntegral W.toScheme ∧
        GeometricallyIrreducible (W.ι ≫ ρ) ∧ IsProjective (W.ι ≫ ρ) ∧
        0 < topologicalKrullDim W.toScheme ∧ Big (canonical (W.ι ≫ ρ)) ∧
        ∀ {L : Scheme.{0}} {u : L ⟶ V} {g' : L ⟶ W.toScheme},
        IsPullback u g' g (W.ι ≫ c) →
        IsDominant g' ∧ ∃ h' : pullback D.t (u ≫ a) ⟶ L,
          h' ≫ u ≫ a = pullback.fst D.t (u ≫ a) ≫ D.s ∧
          h' ≫ g' = pullback.snd D.t (u ≫ a) ≫ g' := by
  obtain ⟨z,hz,hf⟩ := special_target sq hd hb U hu
  refine ⟨z,hz,?_⟩
  intro Z c ρ hs sz
  obtain ⟨W,hc,hi,hg,hp,hpos,hbig,hw⟩ := hf sz
  refine ⟨W,hc,hi,hg,hp,hpos,hbig,?_⟩
  intro L u g' sl
  exact action_component sl a h ha hh U hr hw

#print axioms special_action
end Positive
