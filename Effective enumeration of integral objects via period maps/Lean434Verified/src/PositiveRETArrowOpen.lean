import PositiveRETArrowLift
import PositiveNormCover
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Topology
namespace Positive
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_arrow_open {S : Scheme.{0}} {D : Atlas S}
    {X N V Y P : SchFT ℂ} [AlgebraicGeometry.IsReduced P.X]
    (i : X ⟶ V) [IsOpenImmersion i.hom] (q : V ⟶ N) [Etale q.hom] [IsSeparated q.hom]
    (a : N.X ⟶ D.U) (g : X ⟶ Y)
    (e : pullback D.t ((i ≫ q).hom ≫ a) ≅ P.X) (l : P ⟶ X)
    (hl : e.hom ≫ l.hom = pullback.snd D.t ((i ≫ q).hom ≫ a))
    (r : P ⟶ N) (hr : e.hom ≫ r.hom ≫ a = pullback.fst D.t ((i ≫ q).hom ≫ a) ≫ D.s)
    (u : P.ratPt → V.ratPt) (hc : Continuous u) (hu : ∀ z, r.pt z = q.pt (u z))
    (hg : ∀ z, ∃ x : X.ratPt, i.pt x = u z ∧ g.pt x = g.pt (l.pt z)) :
    HasAction D ((i ≫ q).hom ≫ a) g.hom := by
  choose b hb he using hg
  have hc' : Continuous b := (i.hom.isEmbedding_an i.over).continuous_iff.mpr
    (show Continuous ((i.pt : X.ratPt → V.ratPt) ∘ b) from (funext hb : i.pt ∘ b = u).symm ▸ hc)
  have : Etale (i ≫ q).hom := inferInstanceAs (Etale (i.hom ≫ q.hom))
  have : IsSeparated (i ≫ q).hom := inferInstanceAs (IsSeparated (i.hom ≫ q.hom))
  apply ret_analytic_action (i ≫ q) a g e l hl r hr b hc' _ he
  intro z
  rw [SFT.pt_comp,hb,hu]

#print axioms ret_arrow_open
end Positive
