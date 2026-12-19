import Mathlib
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

open OAI.NumberTheory.Transcendence.Curves

namespace Positive

theorem ret_bundle_cover {I X G : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace G] [DiscreteTopology G] [Finite G] [Nonempty G]
    (Z : FiberBundleCore I X G) :
    FinCovering Z.proj ∧ Function.Surjective Z.proj ∧ T2Space Z.TotalSpace := by
  have hc : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  refine ⟨⟨hc, ?_⟩, FiberBundle.surjective_proj G Z.Fiber, Covering.t2Space hc⟩
  intro x
  refine (Set.finite_range (fun g : G => (⟨x, g⟩ : Z.TotalSpace))).subset ?_
  rintro ⟨y, g⟩ hy
  change y = x at hy
  subst y
  exact ⟨g, rfl⟩

end Positive
