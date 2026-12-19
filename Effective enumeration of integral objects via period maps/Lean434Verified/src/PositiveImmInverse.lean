import Mathlib

open Filter Topology

namespace Positive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem imm_local_inverse {H : E → E} {a : E} (hf : ContDiffAt ℂ 1 H a)
    (hd : HasFDerivAt H (ContinuousLinearMap.id ℂ E) a) :
    ∃ J : E → E, J (H a) = a ∧ ContinuousAt J (H a) ∧
      (∀ᶠ y in 𝓝 (H a), H (J y) = y) ∧
      (∀ᶠ y in 𝓝 (H a), DifferentiableAt ℂ J y) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have he : HasFDerivAt H (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a := hd
  have hJ := hf.to_localInverse he one_ne_zero
  refine ⟨hf.localInverse he one_ne_zero, hf.localInverse_apply_image he one_ne_zero,
    hJ.continuousAt, ?_, ?_⟩
  · let e := hf.toOpenPartialHomeomorph H he one_ne_zero
    have ha : H a ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target he one_ne_zero
    filter_upwards [e.open_target.mem_nhds ha] with y hy
    exact e.right_inv hy
  · obtain ⟨_, u, hu, _, hdu⟩ := contDiffAt_one_iff.mp hJ
    filter_upwards [hu] with y hy
    exact (hdu y hy).differentiableAt

#print axioms imm_local_inverse

end Positive
