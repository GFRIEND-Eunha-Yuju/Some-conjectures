import PositiveImmLinear
import PositiveImmInverse
import PositiveImmLine

open Filter Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

private theorem imm_change_derivative {f : E → F} (D : E →L[ℂ] F) (L : F →L[ℂ] E)
    {x : E} {B : E →L[ℂ] F} (hb : HasFDerivAt f B x) :
    HasFDerivAt (fun z => z + L (f z - D z))
      (ContinuousLinearMap.id ℂ E + L.comp (B - D)) x :=
  (hasFDerivAt_id (𝕜 := ℂ) x).add (L.hasFDerivAt.comp x (hb.sub D.hasFDerivAt))

private theorem imm_transform {f : E → F} (D : E →L[ℂ] F) (L : F →L[ℂ] E)
    (hl : ∀ x, D (L (D x)) = D x) {J : E → E} {y : E}
    (hj : DifferentiableAt ℂ J y) (hf : DifferentiableAt ℂ f (J y))
    (he : ∀ᶠ z in 𝓝 y, J z + L (f (J z) - D (J z)) = z) :
    ∀ v, fderiv ℂ f (J y) (fderiv ℂ J y v) = 0 → D v = 0 := by
  have hd := (imm_change_derivative D L hf.hasFDerivAt).comp y hj.hasFDerivAt
  have hid := hd.unique ((hasFDerivAt_id (𝕜 := ℂ) y).congr_of_eventuallyEq he)
  intro v hv
  have hv' := congrArg (fun T : E →L[ℂ] E => D (T v)) hid
  change D (fderiv ℂ J y v + L (fderiv ℂ f (J y) (fderiv ℂ J y v) -
    D (fderiv ℂ J y v))) = D v at hv'
  rw [hv, zero_sub, map_neg, map_add, map_neg, hl, add_neg_cancel] at hv'
  exact hv'.symm

theorem immersion_exists {f : E → F} {s : Set E} (ho : IsOpen s) (hn : s.Nonempty)
    (hf : ∀ x ∈ s, ContDiffAt ℂ 1 f x)
    (hi : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = f x → y = x) :
    ∃ x ∈ s, Function.Injective (fderiv ℂ f x) := by
  obtain ⟨a,ha,hmin⟩ := imm_min_kernel (fderiv ℂ f) hn
  let D := fderiv ℂ f a
  obtain ⟨L,hl⟩ := imm_inverse D
  let H : E → E := fun z => z + L (f z - D z)
  have hc : ContDiffAt ℂ 1 H a :=
    contDiffAt_id.add (L.contDiff.contDiffAt.comp a ((hf a ha).sub D.contDiff.contDiffAt))
  have hd : HasFDerivAt H (ContinuousLinearMap.id ℂ E) a := by
    have h := imm_change_derivative D L ((hf a ha).differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt H (ContinuousLinearMap.id ℂ E + L.comp (D - D)) a at h
    simpa using h
  obtain ⟨J,hj,hcJ,he,hJ⟩ := imm_local_inverse hc hd
  have ht : Tendsto J (𝓝 (H a)) (𝓝 a) := by simpa only [hj] using hcJ.tendsto
  have hiJ : ∀ᶠ y in 𝓝 (H a), (f ∘ J) y = (f ∘ J) (H a) → y = H a := by
    filter_upwards [he, ht.eventually (hi a ha)] with y hey hy
    simp only [Function.comp_apply, hj]
    intro e
    rw [← hey, hy e]
  refine ⟨a,ha,?_⟩
  have hk : ∀ v, D v = 0 → v = 0 := by
    intro v hv
    refine imm_line (g := f ∘ J) (a := H a) (v := v) ?_ hiJ
    filter_upwards [hJ, ht.eventually (ho.eventually_mem ha), eventually_eventually_nhds.mpr he]
      with y hy hsy hey
    have hfy := (hf _ hsy).differentiableAt one_ne_zero
    exact ⟨_, hfy.hasFDerivAt.comp y hy.hasFDerivAt,
      imm_kernel D (fderiv ℂ f (J y)) (fderiv ℂ J y) (hmin _ hsy)
        (imm_transform D L hl hy hfy hey) v hv⟩
  intro x y hxy
  exact sub_eq_zero.mp (hk (x - y) (by rw [map_sub, sub_eq_zero]; exact hxy))

end
end Positive
