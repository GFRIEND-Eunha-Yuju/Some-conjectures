import PositiveRETBundleCore
import PositiveRETBundleContinuous
import PositiveRETBundleCover

open OAI.NumberTheory.Transcendence.Curves
namespace Positive
noncomputable section

variable {I X G : Type} [TopologicalSpace X] [T2Space X] [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G]

theorem ret_bundle_data (Z : FiberBundleCore I X G)
    (he : ∀ i j x (v g : G), Z.coordChange i j x (v * g) = Z.coordChange i j x v * g) :
    FinCovering Z.proj ∧ Function.Surjective Z.proj ∧ T2Space Z.TotalSpace ∧
      (∀ g, Continuous (retDeck Z g)) ∧ (∀ x, retDeck Z 1 x = x) ∧
      (∀ g k x, retDeck Z (g * k) x = retDeck Z g (retDeck Z k x)) ∧
      (∀ g x, Z.proj (retDeck Z g x) = Z.proj x) ∧
      (∀ x g, retDeck Z g x = x → g = 1) ∧
      ∀ x y, Z.proj x = Z.proj y → ∃ g, retDeck Z g x = y := by
  obtain ⟨h,hf,hT⟩ := ret_bundle_cover Z
  exact ⟨h,hf,hT,ret_deck_continuous Z he,ret_deck_laws Z⟩

theorem ret_bundle (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hU : ∀ x, ∃ i, x ∈ U i) (t : I → I → X → G)
    (ht : ∀ i j, ContinuousOn (t i j) (U i ∩ U j))
    (h1 : ∀ i x, x ∈ U i → t i i x = 1)
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → t j k x * t i j x = t i k x) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (f : E → X) (a : G → E → E),
      FinCovering f ∧ Function.Surjective f ∧ (∀ g, Continuous (a g)) ∧
      (∀ x, a 1 x = x) ∧ (∀ g k x, a (g * k) x = a g (a k x)) ∧
      (∀ g x, f (a g x) = f x) ∧ (∀ x g, a g x = x → g = 1) ∧
      ∀ x y, f x = f y → ∃ g, a g x = y := by
  let Z := retBundleCore U ho hU t ht h1 hm
  obtain ⟨h,hf,hT,hc,hl⟩ := ret_bundle_data Z
    (fun i j x v g => (mul_assoc (t i j x) v g).symm)
  exact ⟨Z.TotalSpace, inferInstance, hT, Z.proj, retDeck Z, h,hf,hc,hl⟩

#print axioms ret_bundle
end
end Positive
