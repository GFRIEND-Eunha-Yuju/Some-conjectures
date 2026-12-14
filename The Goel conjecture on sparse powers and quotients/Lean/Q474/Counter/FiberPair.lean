import Q474.Counter.FiberBound
import Q474.Counter.JointPatches

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

set_option maxHeartbeats 3600000 in
theorem effective_fiber_pair :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      ESCH K X Y, INPUT (a : K) (rel : List Rational.Code)
        (T : AP K) (e : T.obj ⟶ X) (p : Y ⟶ X)
        (s : Shape) (g : Y ⟶ target s (base (Sp K)))
        (qs : List (MvPolynomial (Fin s.n) K))
        (t : Shape) (h : Y ⟶ target t (base (Sp K)))
        (rs : List (MvPolynomial (Fin t.n) K)) (f : MvPolynomial (Fin T.n) K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : IsClosedImmersion g.hom) (hh : IsClosedImmersion h.hom)
        (A D : Set Y.X) (_ : (shapeEmbedding g hg).CutsOut A qs)
        (_ : (shapeEmbedding h hh).CutsOut D rs)
        (_ : ∀ (F : Type) [Field F] (z : T.obj.X.pt F) (y : Y.X.pt F),
          p.hom.pt y = e.hom.pt z → y.support ∉ A)
        (_ : ∀ (F : Type) [Field F] (z : T.obj.X.pt F) (y : Y.X.pt F),
          p.hom.pt y = e.hom.pt z → y.support ∈ D →
          f.eval₂ (T.obj.π.pt z).toRingHom (T.atPt z) = 0),
      FIND P : ℕ, 0 < P ∧
        ∃ (us : Fin s.n → List (MvPolynomial (Fin T.n ⊕ Fin s.n) K))
          (vs : Fin t.n → List (MvPolynomial (Fin T.n ⊕ Fin t.n) K)),
        (∀ j, FiberChart T e p (shapeEmbedding g hg) j (us j)) ∧
        (∀ j, FiberChart T e p (shapeEmbedding h hh) j (vs j)) ∧
          PatchBound P us qs 1 ∧ PatchBound P vs rs f) := by
  eff_intro' K X Y a rel T e p s g qs t h rs f hgen ha hr hg hh A D hA hD hu hv
  eff_obtain u hu' := effective_fiber_bound K X Y a rel T e p s g qs 1 hgen ha hr hg A hA
    (fun F _ z y hy hd => (hu F z y hy hd).elim)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain v hv' := effective_fiber_bound K X Y a rel T e p t h rs f hgen ha hr hh D hD hv
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use u.2 * v.2
  · eff
  have hpos := Nat.mul_pos hu'.2.1 hv'.2.1
  exact ⟨hpos,u.1,v.1,hu'.1,hv'.1,patchBound_dvd hu'.2 (dvd_mul_right _ _) hpos,
    patchBound_dvd hv'.2 (dvd_mul_left _ _) hpos⟩

end
end Q474.Counter
