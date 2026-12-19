import BigPeriod

/-! # A finite immersive subfamily of a light family

All components are scalar. In particular, we put no norm or differentiability
condition on the product of the targets. The index set need not be countable.
-/
open Filter Topology Metric Module
namespace Positive.Light
noncomputable section
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem line_zero_family {g : E → I → ℂ} {a v : E}
    (hg : ∀ᶠ x in 𝓝 a, ∀ i, ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun z => g z i) L x ∧ L v = 0)
    (hi : At g a) : v = 0 := by
  obtain ⟨s,hs,hdc⟩ := hi
  let line : ℂ → E := fun z => a + z • v
  have hline (z : ℂ) : HasDerivAt line v z := by
    simpa [line] using ((hasDerivAt_id' z).smul_const v).const_add a
  have ht : Tendsto line (𝓝 0) (𝓝 a) := by
    have h := (hline 0).continuousAt.tendsto
    rw [show line 0 = a by simp [line]] at h
    exact h
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hg.and (show ∀ᶠ y in 𝓝 a, y ∈ s from hs)))
  have hd (i : I) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : HasDerivAt ((fun y => g y i) ∘ line) 0 z := by
    obtain ⟨L, hL, hv⟩ := (hb (mem_ball.mp hz)).1 i
    rw [← hv]
    exact hL.comp_hasDerivAt z (hline z)
  obtain ⟨z, hz, hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) r from ball_mem_nhds _ hr)).and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ)).exists
  have hsub : line '' ball (0 : ℂ) r ⊆ {y | y ∈ s ∧ g y = g a} := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨(hb (mem_ball.mp hy)).2, ?_⟩
    funext i
    have he : ((fun z => g z i) ∘ line) y = ((fun z => g z i) ∘ line) 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
        (fun x hx => (hd i x hx).differentiableAt.differentiableWithinAt)
        (fun {x} hx => (hd i x hx).deriv) hy (mem_ball_self hr)
    simpa only [Function.comp_apply, show line 0 = a by simp [line]] using he
  have hsing := hdc _ hsub ((convex_ball (0 : ℂ) r).isPreconnected.image line
    (fun z _ => (hline z).continuousAt.continuousWithinAt))
  have ha : line z = a := hsing ⟨z,hz,rfl⟩ ⟨0,mem_ball_self hr,by simp [line]⟩
  have hv : z • v = 0 := add_left_cancel (show a + z • v = a + 0 by
    rw [add_zero]; exact ha)
  exact (smul_eq_zero.mp hv).resolve_left hne

theorem family_kernel {m : ℕ} (D B : E →L[ℂ] (Fin m → ℂ)) (T : E →L[ℂ] E)
    (W : Submodule ℂ E) (hw : W ≤ B.toLinearMap.ker)
    (h : finrank ℂ D.toLinearMap.ker ≤ finrank ℂ W)
    (hk : ∀ v, B (T v) = 0 → D v = 0) : ∀ v, D v = 0 → T v ∈ W := by
  let C := B.toLinearMap.comp T.toLinearMap
  have hsub : C.ker ≤ D.toLinearMap.ker := fun v hv => hk v hv
  have hr : C.range ≤ B.toLinearMap.range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨T v,rfl⟩
  have hdim := Submodule.finrank_mono hr
  have hc := C.finrank_range_add_finrank_ker
  have hb := B.toLinearMap.finrank_range_add_finrank_ker
  have h₁ := Submodule.finrank_mono hsub
  have h₂ := Submodule.finrank_mono hw
  have heq := Submodule.eq_of_le_of_finrank_eq hw (by omega)
  rw [heq]
  exact imm_kernel D B T (h.trans h₂) hk

end
end Positive.Light
