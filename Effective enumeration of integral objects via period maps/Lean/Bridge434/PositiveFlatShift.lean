import Mathlib

open Topology
open scoped unitInterval
namespace Positive
set_option maxHeartbeats 2200000

variable {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {F : A → E} (hF : Continuous F)

include hF in
theorem flat_lift_endpoint {a b : A} (γ : Path a b) (w : C(I, X))
    (hw : ∀ t, w t = p (F (γ t))) (h₀ : w 0 = p (F a)) :
    hp.liftPath w (F a) h₀ 1 = F b := by
  have he : (fun t => hp.liftPath w (F a) h₀ t) = F ∘ γ :=
    hp.eq_of_comp_eq (hp.liftPath w (F a) h₀).continuous (hF.comp γ.continuous)
      (funext fun t => (congrFun (hp.liftPath_lifts w (F a) h₀) t).trans (hw t))
      0 ((hp.liftPath_zero w (F a) h₀).trans (congrArg F γ.source).symm)
  exact (congrFun he 1).trans (congrArg F γ.target)

include hp hF in
theorem flat_shift_of_lift [PreconnectedSpace A] (shiftMap : A → A) (hshiftMap : Continuous shiftMap)
    (he : p ∘ F ∘ shiftMap = p ∘ F) {a : A} (γ : Path a (shiftMap a)) (w : C(I, X))
    (hw : ∀ t, w t = p (F (γ t))) (h₀ : w 0 = p (F a))
    (hclosed : hp.liftPath w (F a) h₀ 1 = F a) : F ∘ shiftMap = F :=
  hp.eq_of_comp_eq (hF.comp hshiftMap) hF he a
    ((flat_lift_endpoint hp hF γ w hw h₀).symm.trans hclosed)

theorem flat_shift [PreconnectedSpace A] (shiftMap : A → A) (hshiftMap : Continuous shiftMap)
    (he : p ∘ F ∘ shiftMap = p ∘ F) {a : A} (γ : Path a (shiftMap a))
    (hclosed : hp.liftPath (γ.map (hp.continuous.comp hF)).toContinuousMap (F a)
      (γ.map (hp.continuous.comp hF)).source 1 = F a) : F ∘ shiftMap = F :=
  flat_shift_of_lift hp hF shiftMap hshiftMap he γ (γ.map (hp.continuous.comp hF)).toContinuousMap
    (fun _ => rfl) (γ.map (hp.continuous.comp hF)).source hclosed

#print axioms flat_shift
end Positive


