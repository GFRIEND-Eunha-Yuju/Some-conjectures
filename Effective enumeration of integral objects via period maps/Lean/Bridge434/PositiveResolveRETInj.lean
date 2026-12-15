import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem resolve_hinj {T Y N B : Scheme.{0}} [IsReduced Y] (p : T ⟶ Y)
    [Surjective p] [QuasiCompact p] (r : Y ⟶ N) (hr : IntegralLLP r) (v : T ⟶ B)
    (q : B ⟶ N) (hw : v ≫ q = p ≫ r) : Function.Injective q.appTop.hom := by
  have : IsDominant p := ⟨p.surjective.denseRange⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant p
  intro a b hab
  apply hr.appTop_injective
  apply p.app_injective ⊤
  have e := congrArg (fun f : T ⟶ N => f.appTop) hw
  simp only [Scheme.Hom.comp_appTop] at e
  exact (ConcreteCategory.congr_hom e a).symm.trans
    ((congrArg (fun z => v.appTop z) hab).trans (ConcreteCategory.congr_hom e b))

#print axioms resolve_hinj
end Positive

