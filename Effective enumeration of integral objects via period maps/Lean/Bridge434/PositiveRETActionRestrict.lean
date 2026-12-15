import PositiveRETArrowOpen
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_action_restrict {S : Scheme.{0}} {D : Atlas S} [IsSeparated D.t] [QuasiCompact D.t]
    {N V X Y : SchFT ℂ} [Smooth X.π] (a : N.X ⟶ D.U)
    (q : V ⟶ N) [Etale q.hom] [IsSeparated q.hom]
    (i : X ⟶ V) [IsOpenImmersion i.hom] (g : X ⟶ Y)
    (ha : HasAction D a N.π)
    (hs : ∀ (P : SchFT ℂ) (l : P ⟶ X) (r : P ⟶ N)
      (e : pullback D.t ((i ≫ q).hom ≫ a) ≅ P.X),
      e.hom ≫ l.hom = pullback.snd D.t ((i ≫ q).hom ≫ a) →
      e.hom ≫ r.hom ≫ a = pullback.fst D.t ((i ≫ q).hom ≫ a) ≫ D.s →
      ∃ b : P ⟶ V, b ≫ q = r ∧ ∀ z : P.ratPt,
        ∃ x : X.ratPt, i.pt x = b.pt z ∧ g.pt x = g.pt (l.pt z)) :
    HasAction D ((i ≫ q).hom ≫ a) g.hom := by
  obtain ⟨P,e,l,r,hred,hl,hr⟩ := ret_arrow_lift (i ≫ q) a ha
  obtain ⟨b,hb,hg⟩ := hs P l r e hl hr
  refine ret_arrow_open i q a g e l hl r hr b.pt (b.hom.continuous_an b.over) ?_ hg
  intro z
  rw [← hb,SFT.pt_comp]

#print axioms ret_action_restrict
end Positive
