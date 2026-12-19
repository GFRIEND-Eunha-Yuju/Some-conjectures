import Mathlib

namespace Positive
noncomputable section

variable {I X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [DiscreteTopology G]

def retBundleCore (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hU : ∀ x, ∃ i, x ∈ U i) (t : I → I → X → G)
    (ht : ∀ i j, ContinuousOn (t i j) (U i ∩ U j))
    (h1 : ∀ i x, x ∈ U i → t i i x = 1)
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → t j k x * t i j x = t i k x) :
    FiberBundleCore I X G where
  baseSet := U
  isOpen_baseSet := ho
  indexAt := fun x => (hU x).choose
  mem_baseSet_at := fun x => (hU x).choose_spec
  coordChange := fun i j x v => t i j x * v
  coordChange_self := by
    intro i x hx v
    rw [h1 i x hx, one_mul]
  continuousOn_coordChange := by
    intro i j
    have cm : Continuous (fun p : G × G => p.1 * p.2) := continuous_of_discreteTopology
    have cf : ContinuousOn (fun p : X × G => t i j p.1) ((U i ∩ U j) ×ˢ Set.univ) :=
      (ht i j).comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact cm.comp_continuousOn (cf.prodMk continuous_snd.continuousOn)
  coordChange_comp := by
    intro i j k x hx v
    rw [← mul_assoc, hm i j k x hx.1.1 hx.1.2 hx.2]

end
end Positive
