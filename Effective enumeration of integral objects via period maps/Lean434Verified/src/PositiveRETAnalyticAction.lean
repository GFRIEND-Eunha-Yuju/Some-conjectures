import PositiveRETMapFull
import PositiveSpreadDiagram
import OAI.NumberTheory.Transcendence.Geo.Point.Section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_analytic_action {S : Scheme.{0}} {D : Atlas S}
    {X N Y P : SchFT ℂ} [IsReduced P.X]
    (q : X ⟶ N) [Etale q.hom] [IsSeparated q.hom] (a : N.X ⟶ D.U) (g : X ⟶ Y)
    (e : pullback D.t (q.hom ≫ a) ≅ P.X) (l : P ⟶ X)
    (hl : e.hom ≫ l.hom = pullback.snd D.t (q.hom ≫ a))
    (r : P ⟶ N) (hr : e.hom ≫ r.hom ≫ a = pullback.fst D.t (q.hom ≫ a) ≫ D.s)
    (u : P.ratPt → X.ratPt) (hc : Continuous u) (hu : ∀ z, r.pt z = q.pt (u z))
    (hg : ∀ z, g.pt (u z) = g.pt (l.pt z)) :
    HasAction D (q.hom ≫ a) g.hom := by
  obtain ⟨b,hb,he⟩ := ret_full r q u hc hu
  have hbg : b ≫ g = l ≫ g := by
    apply SFT.Hom.ext_ratPt
    intro z
    rw [SFT.pt_comp,SFT.pt_comp,he,hg]
  have h₁ : b.hom ≫ g.hom = l.hom ≫ g.hom := congrArg SFT.Hom.hom hbg
  have h₂ : b.hom ≫ q.hom = r.hom := congrArg SFT.Hom.hom hb
  refine ⟨e.hom ≫ b.hom,?_,?_⟩
  · rw [Category.assoc,h₁,← Category.assoc,hl]
  · rw [Category.assoc,← Category.assoc b.hom,h₂,hr]

#print axioms ret_analytic_action
end Positive
