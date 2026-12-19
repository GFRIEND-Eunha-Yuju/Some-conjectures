import Mathlib

namespace Positive

variable {I X R G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]

def retBundleArrow (Z : FiberBundleCore I X G) (s t : R → X) (c : I → I → R → G)
    (r : R) (z : Z.TotalSpace) : Z.TotalSpace :=
  ⟨t r, c (Z.indexAt (s r)) (Z.indexAt (t r)) r * (show G from z.2)⟩

theorem ret_bundle_arrow_chart (Z : FiberBundleCore I X G) (tr : I → I → X → G)
    (htr : ∀ i j x v, Z.coordChange i j x v = tr i j x * v)
    (s t : R → X) (c : I → I → R → G)
    (hchange : ∀ i j i' j' r, s r ∈ Z.baseSet i → t r ∈ Z.baseSet j →
      s r ∈ Z.baseSet i' → t r ∈ Z.baseSet j' →
      c i' j' r * tr i i' (s r) = tr j j' (t r) * c i j r)
    (r : R) (z : Z.TotalSpace) (hz : s r = Z.proj z)
    (i j : I) (hi : s r ∈ Z.baseSet i) (hj : t r ∈ Z.baseSet j) :
    (Z.localTriv j (retBundleArrow Z s t c r z)).2 =
      c i j r * (Z.localTriv i z).2 := by
  have eq := hchange (Z.indexAt (s r)) (Z.indexAt (t r)) i j r
    (Z.mem_baseSet_at _) (Z.mem_baseSet_at _) hi hj
  change s r = z.1 at hz
  suffices aux : ∀ v : G, Z.coordChange (Z.indexAt (t r)) j (t r)
      (c (Z.indexAt (s r)) (Z.indexAt (t r)) r * v) =
      c i j r * Z.coordChange (Z.indexAt z.1) i z.1 v from aux z.2
  intro v
  rw [htr,htr,← mul_assoc,← eq,mul_assoc]
  exact congrArg (fun x => c i j r * (tr (Z.indexAt x) i x * v)) hz

end Positive
