import Mathlib

open Topology
namespace Positive
set_option maxHeartbeats 3000000

theorem ret_open_descend_on {R P G : Type} [TopologicalSpace R] [TopologicalSpace P]
    [TopologicalSpace G] (q : R → P) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (A : Set P) (c : R → G) (hc : ContinuousOn c (q ⁻¹' A))
    (d : P → G) (hd : ∀ r, q r ∈ A → d (q r) = c r) : ContinuousOn d A := by
  rw [continuousOn_iff_continuous_restrict] at hc ⊢
  apply continuous_def.mpr
  intro W hW
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp (hW.preimage hc)
  refine isOpen_induced_iff.mpr ⟨q '' O,ho _ hO,?_⟩
  ext x
  change x.val ∈ q '' O ↔ d x.val ∈ W
  constructor
  · rintro ⟨r,hr,er⟩
    have ha : q r ∈ A := er.symm ▸ x.property
    rw [← er,hd r ha]
    exact (Set.ext_iff.mp he (⟨r,ha⟩ : ↥(q ⁻¹' A))).mp hr
  · intro hx
    obtain ⟨r,er⟩ := hs x.val
    have ha : q r ∈ A := er.symm ▸ x.property
    refine ⟨r,(Set.ext_iff.mp he (⟨r,ha⟩ : ↥(q ⁻¹' A))).mpr ?_,er⟩
    change c r ∈ W
    rwa [← hd r ha,er]

#print axioms ret_open_descend_on
end Positive
