import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
import OAI.NumberTheory.EffectiveVojta.AffinePatchCover

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Bridge434.Jac

theorem patch_tangent_injective {X : Scheme.{0}} {K k : Type}
    [Field K] [Field k] {π : X ⟶ Sp K} (P : Patch π)
    {x : X.pt k} (hx : x.support ∈ P.U) :
    Function.Injective (fun v : π.Tangent x => fun i => v.raw (P.z i)) := by
  intro v w h
  apply Scheme.Hom.Tangent.dualPt_injective
  apply P.pt_ext
  · rwa [v.support_dualPt]
  · rwa [w.support_dualPt]
  · rw [v.pt_dualPt, w.pt_dualPt]
  · unfold Patch.coord
    apply congrArg List.ofFn
    funext i
    change v.dualPt.eval (P.z i) = w.dualPt.eval (P.z i)
    have hi : v.raw (P.z i) = w.raw (P.z i) := congrFun h i
    rw [v.eval_dualPt, w.eval_dualPt, hi]

end Bridge434.Jac
