import Q474.Counter.FiberReduction
import Q474.Geometry.EffectiveFiberChart

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

set_option maxHeartbeats 2200000 in
theorem effective_fiber_bound :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      ESCH K X Y, INPUT (a : K) (rel : List Rational.Code)
        (T : AP K) (e : T.obj ⟶ X) (p : Y ⟶ X)
        (s : Shape) (g : Y ⟶ target s (base (Sp K)))
        (qs : List (MvPolynomial (Fin s.n) K)) (f : MvPolynomial (Fin T.n) K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : IsClosedImmersion g.hom)
        (D : Set Y.X) (_ : (shapeEmbedding g hg).CutsOut D qs)
        (_ : ∀ (F : Type) [Field F] (z : T.obj.X.pt F) (y : Y.X.pt F),
          p.hom.pt y = e.hom.pt z → y.support ∈ D →
          f.eval₂ (T.obj.π.pt z).toRingHom (T.atPt z) = 0),
      FIND v : (Fin s.n → List (MvPolynomial (Fin T.n ⊕ Fin s.n) K)) × ℕ,
        (∀ j, FiberChart T e p (shapeEmbedding g hg) j (v.1 j)) ∧
          PatchBound v.2 v.1 qs f) := by
  eff_intro' K X Y a rel T e p s g qs f hgen ha hr hg D hd hs
  eff_obtain ps hp := can_choose_find (Fin s.n)
    (fun _ => List (MvPolynomial (Fin T.n ⊕ Fin s.n) K))
    (fun j l => FiberChart T e p (shapeEmbedding g hg) j l)
  · eff
  · eff_intro j
    eff_apply effective_fiber_chart K X Y T e p s g j hg <;> eff
  let c : Solvers.Homogeneous Y.π D := ⟨∅,shapeEmbedding g hg,qs,hd⟩
  have hh : ∀ j, ChartZeros j (ps j) qs f := fiber_chart_zeros c hp f hs
  eff_obtain B hB := effective_patchBound K a rel T.n s.n ps qs f hgen ha hr hh
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use (ps,B)
  · eff
  exact ⟨hp,hB⟩

end
end Q474.Counter

