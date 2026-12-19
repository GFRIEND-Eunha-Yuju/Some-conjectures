import OrbitChartBase
import OAI.NumberTheory.Transcendence.Geo.Point.Local

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem arrow_action {F : Type} [Field F] {S V Y : Scheme.{0}} {D : Atlas S}
    (a : V ⟶ D.U) (π : V ⟶ Sp F) (g : V ⟶ Y)
    (h : pullback D.t a ⟶ V)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hπ : h ≫ π = pullback.snd D.t a ≫ π)
    (hg : h ≫ g = pullback.snd D.t a ≫ g)
    {x y : Sp F ⟶ D.U} (z : V.pt F) (hz : z.hom ≫ a = y)
    (hxy : OrbitChart.Rel (D := D) x y) :
    ∃ z' : V.pt F, z'.hom ≫ a = x ∧ π.pt z' = π.pt z ∧ g.pt z' = g.pt z := by
  obtain ⟨r,hs,ht⟩ := hxy
  let w := pullback.lift r z.hom (ht.trans hz.symm)
  have hw₁ : w ≫ pullback.fst D.t a = r := pullback.lift_fst ..
  have hw₂ : w ≫ pullback.snd D.t a = z.hom := pullback.lift_snd ..
  refine ⟨⟨w ≫ h⟩, ?_, Scheme.pt.ext ?_, Scheme.pt.ext ?_⟩
  · change (w ≫ h) ≫ a = x
    rw [Category.assoc, ha, ← Category.assoc, hw₁, hs]
  · change (w ≫ h) ≫ π = z.hom ≫ π
    rw [Category.assoc, hπ, ← Category.assoc, hw₂]
  · change (w ≫ h) ≫ g = z.hom ≫ g
    rw [Category.assoc, hg, ← Category.assoc, hw₂]

end Positive
