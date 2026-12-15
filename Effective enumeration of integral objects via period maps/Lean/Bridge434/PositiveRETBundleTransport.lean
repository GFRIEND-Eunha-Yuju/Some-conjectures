import PositiveRETBundleCore
import PositiveRETBundleDiscrete
import PositiveRETBundleArrow

namespace Positive
set_option maxHeartbeats 1600000

theorem ret_bundle_transport {I X R G : Type} [TopologicalSpace X] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (U : I → Set X) (ho : ∀ i, IsOpen (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (tr : I → I → X → G) (htr : ∀ i j, ContinuousOn (tr i j) (U i ∩ U j))
    (h1 : ∀ i x, x ∈ U i → tr i i x = 1)
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → tr j k x * tr i j x = tr i k x)
    (s t : R → X) (c : I → I → R → G) (hs : Continuous s) (ht : Continuous t)
    (hc : ∀ i j, ContinuousOn (c i j) (s ⁻¹' U i ∩ t ⁻¹' U j))
    (hchange : ∀ i j i' j' r, s r ∈ U i → t r ∈ U j → s r ∈ U i' → t r ∈ U j' →
      c i' j' r * tr i i' (s r) = tr j j' (t r) * c i j r)
    (e : X → R) (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x)
    (hid : ∀ i x, x ∈ U i → c i i (e x) = 1) :
    ∃ Z : FiberBundleCore I X G,
      Z.baseSet = U ∧ (∀ i j x v, Z.coordChange i j x v = tr i j x * v) ∧
      IsCoveringMap Z.proj ∧ Function.Surjective Z.proj ∧
      (∀ g, Continuous (retDeck Z g)) ∧ (∀ g x, Z.proj (retDeck Z g x) = Z.proj x) ∧
      (∀ x, Function.Injective (fun g => retDeck Z g x)) ∧
      (∀ x y, Z.proj x = Z.proj y → ∃ g, retDeck Z g x = y) ∧
      (∀ r x, Z.proj x = s r → Z.proj (retBundleArrow Z s t c r x) = t r) ∧
      (∀ {Y : Type} [TopologicalSpace Y] (r : Y → R) (z : Y → Z.TotalSpace),
        Continuous r → Continuous z → (∀ y, Z.proj (z y) = s (r y)) →
        Continuous (fun y => retBundleArrow Z s t c (r y) (z y))) ∧
      (∀ x, retDeck Z 1 x = x) ∧
      (∀ g k x, retDeck Z (g * k) x = retDeck Z g (retDeck Z k x)) ∧
      (∀ x y, Z.proj y = x → retBundleArrow Z s t c (e x) y = y) ∧
      ∀ r g z, retBundleArrow Z s t c r (retDeck Z g z) =
        retDeck Z g (retBundleArrow Z s t c r z) := by
  let Z := retBundleCore U ho hU tr htr h1 hm
  have hcoord : ∀ i j x v, Z.coordChange i j x v = tr i j x * v := fun _ _ _ _ => rfl
  obtain ⟨h,hf,ha,hover,hinj,htrans,hone,hmul⟩ := ret_bundle_discrete Z
    (fun i j x v g => (mul_assoc (tr i j x) v g).symm)
  refine ⟨Z,rfl,hcoord,h,hf,ha,hover,hinj,htrans,fun _ _ _ => rfl,?_,hone,hmul,?_,
    ret_bundle_arrow_deck Z s t c⟩
  · intro Y _ r z hr hz he
    exact ret_bundle_arrow_continuous_map Z tr hcoord s t c hs ht hc hchange r z hr hz he
  · intro x y hy
    refine ret_bundle_arrow_id Z s t c (e x) ((es x).trans (et x).symm) ?_ y
      ((es x).trans hy.symm)
    intro i hi
    rw [es] at hi
    exact hid i x hi

#print axioms ret_bundle_transport
end Positive
