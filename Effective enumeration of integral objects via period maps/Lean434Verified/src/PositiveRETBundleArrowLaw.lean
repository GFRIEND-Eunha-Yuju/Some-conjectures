import PositiveRETBundleArrowDef
import PositiveRETBundleAction

namespace Positive

variable {I X R G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (Z : FiberBundleCore I X G) (s t : R → X) (c : I → I → R → G)

theorem ret_bundle_arrow_deck (r : R) (g : G) (z : Z.TotalSpace) :
    retBundleArrow Z s t c r (retDeck Z g z) =
      retDeck Z g (retBundleArrow Z s t c r z) := by
  exact congrArg (fun w : G => (⟨t r,w⟩ : Z.TotalSpace))
    (mul_assoc (c (Z.indexAt (s r)) (Z.indexAt (t r)) r) (show G from z.2) g⁻¹).symm

theorem ret_bundle_arrow_id (r : R) (hst : s r = t r)
    (hid : ∀ i, s r ∈ Z.baseSet i → c i i r = 1)
    (z : Z.TotalSpace) (hz : s r = Z.proj z) :
    retBundleArrow Z s t c r z = z := by
  have e := hid _ (Z.mem_baseSet_at (s r))
  have h : c (Z.indexAt (s r)) (Z.indexAt (t r)) r = 1 := by
    rw [← hst, e]
  change s r = z.1 at hz
  unfold retBundleArrow
  rw [h, one_mul]
  exact congrArg (fun y : X => (⟨y, (show G from z.2)⟩ : Z.TotalSpace)) (hst.symm.trans hz)

theorem ret_bundle_arrow_comp (r u v : R) (hru : t r = s u)
    (hsv : s v = s r) (htv : t v = t u)
    (hm : ∀ i j k, s r ∈ Z.baseSet i → t r ∈ Z.baseSet j → t u ∈ Z.baseSet k →
      c j k u * c i j r = c i k v) (z : Z.TotalSpace) :
    retBundleArrow Z s t c u (retBundleArrow Z s t c r z) =
      retBundleArrow Z s t c v z := by
  have e := hm _ _ _ (Z.mem_baseSet_at (s r)) (Z.mem_baseSet_at (t r))
    (Z.mem_baseSet_at (t u))
  suffices aux : ∀ w : G,
      (⟨t u, c (Z.indexAt (s u)) (Z.indexAt (t u)) u *
        (c (Z.indexAt (s r)) (Z.indexAt (t r)) r * w)⟩ : Z.TotalSpace) =
      (⟨t v, c (Z.indexAt (s v)) (Z.indexAt (t v)) v * w⟩ : Z.TotalSpace) from aux z.2
  intro w
  rw [← hru, hsv, htv]
  apply congrArg (fun a : G => (⟨t u,a⟩ : Z.TotalSpace))
  rw [← mul_assoc, e]

end Positive
