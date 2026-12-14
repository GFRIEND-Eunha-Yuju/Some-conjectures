import Q474.Counter.JointPatches
import Q474.Counter.PatchContact
import Q474.Decision.FiberChart

open AlgebraicGeometry CategoryTheory Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.EffectiveVojta
open scoped Classical
namespace Q474.Counter

variable {K : Type} [Field K] [NumberField K] {X Y : SchFT K}
    {T : AP K} {e : T.obj ⟶ X} {p : Y ⟶ X} {D : Set Y.X}

theorem fiber_chart_zeros (c : Homogeneous Y.π D)
    {ps : Fin c.embedding.n → List (MvPolynomial (Fin T.n ⊕ Fin c.embedding.n) K)}
    (h : ∀ j, FiberChart T e p c.embedding j (ps j))
    (f : MvPolynomial (Fin T.n) K)
    (hs : ∀ (F : Type) [Field F] (z : T.obj.X.pt F) (y : Y.X.pt F),
      p.hom.pt y = e.hom.pt z → y.support ∈ D →
      f.eval₂ (T.obj.π.pt z).toRingHom (T.atPt z) = 0) :
    ∀ j, ChartZeros j (ps j) c.equations f := by
  intro j F _ r t w hj hp hq
  obtain ⟨z,y,hz,ht,hy,hw⟩ := (h j F r t w hj).mp hp
  have hb : Y.π.pt y = Sp.pt r := by rw [← p.pt_over,hy,e.pt_over,hz]
  have hd := hit_of_coordinates_zero c y w hw (by
    rw [hb,Sp.toRingHom_pt]
    exact hq)
  have hv := hs F z y hy hd
  rwa [hz,Sp.toRingHom_pt,ht] at hv

theorem fiber_chart_orbit {F : Type} [Field F] (c : Homogeneous Y.π D)
    {ps : Fin c.embedding.n → List (MvPolynomial (Fin T.n ⊕ Fin c.embedding.n) K)}
    (h : ∀ j, FiberChart T e p c.embedding j (ps j))
    {r : K →+* F} {t : Fin T.n → F} (z : T.obj.X.pt F) (y : Y.X.pt F)
    (hz : T.obj.π.pt z = Sp.pt r) (ht : T.atPt z = t) (hy : p.hom.pt y = e.hom.pt z) :
    ∀ j w, c.embedding.Rep y w → w j = 1 → ∀ q ∈ ps j, q.eval₂ r (Sum.elim t w) = 0 :=
  fun j w hw hj => (h j F r t w hj).mpr ⟨z,y,hz,ht,hy,hw⟩

end Q474.Counter
