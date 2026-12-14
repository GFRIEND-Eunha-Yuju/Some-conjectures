import Q473.Division.SimpleProjection

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge IntermediateField
namespace Q473.Division

theorem pointwise_quasi_inverse {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    (f : X →+ Z) (hs : Function.Surjective f) [Finite f.ker] :
    ∃ r : Z →+ X, ∀ x : X, r (f x) = Nat.card f.ker • x := by
  choose g hg using hs
  have h (x : X) : Nat.card f.ker • g (f x) = Nat.card f.ker • x := by
    have hker : g (f x) - x ∈ f.ker := by
      change f (g (f x) - x) = 0
      rw [map_sub, hg, sub_self]
    have hzero := congrArg (fun t : f.ker => (t : X))
      (show Nat.card f.ker • (⟨_, hker⟩ : f.ker) = 0 from card_nsmul_eq_zero')
    change Nat.card f.ker • (g (f x) - x) = 0 at hzero
    rw [smul_sub] at hzero
    exact sub_eq_zero.mp hzero
  refine ⟨{ toFun := fun z => Nat.card f.ker • g z
            map_zero' := ?_
            map_add' := ?_ }, h⟩
  · simpa only [map_zero, smul_zero] using h 0
  · intro x y
    have hxy := h (g x + g y)
    rw [map_add, hg, hg, smul_add] at hxy
    exact hxy
end Q473.Division
