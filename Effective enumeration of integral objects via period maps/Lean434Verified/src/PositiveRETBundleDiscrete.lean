import PositiveRETBundleContinuous

namespace Positive

theorem ret_bundle_discrete {I X G : Type} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (Z : FiberBundleCore I X G)
    (he : ∀ i j x (v g : G), Z.coordChange i j x (v * g) = Z.coordChange i j x v * g) :
    IsCoveringMap Z.proj ∧ Function.Surjective Z.proj ∧
      (∀ g, Continuous (retDeck Z g)) ∧
      (∀ g x, Z.proj (retDeck Z g x) = Z.proj x) ∧
      (∀ x, Function.Injective (fun g => retDeck Z g x)) ∧
      (∀ x y, Z.proj x = Z.proj y → ∃ g, retDeck Z g x = y) ∧
      (∀ x, retDeck Z 1 x = x) ∧
      (∀ g k x, retDeck Z (g * k) x = retDeck Z g (retDeck Z k x)) := by
  obtain ⟨h1, hm, hp, _, ht⟩ := ret_deck_laws Z
  refine ⟨FiberBundle.isCoveringMap (F := G) (E := Z.Fiber),
    FiberBundle.surjective_proj G Z.Fiber, ret_deck_continuous Z he, hp, ?_, ht, h1, hm⟩
  intro x g k h
  have e : (show G from x.2) * g⁻¹ = (show G from x.2) * k⁻¹ :=
    congrArg (fun z : Z.TotalSpace => (show G from z.2)) h
  exact inv_injective (mul_left_cancel e)

end Positive
