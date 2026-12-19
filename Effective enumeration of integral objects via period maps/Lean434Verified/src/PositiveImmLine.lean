import Mathlib

open Filter Topology Metric

namespace Positive

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem imm_line {g : E → F} {a v : E}
    (hg : ∀ᶠ x in 𝓝 a, ∃ L : E →L[ℂ] F, HasFDerivAt g L x ∧ L v = 0)
    (hi : ∀ᶠ x in 𝓝 a, g x = g a → x = a) : v = 0 := by
  let line : ℂ → E := fun z => a + z • v
  have hline (z : ℂ) : HasDerivAt line v z := by
    simpa [line] using ((hasDerivAt_id' z).smul_const v).const_add a
  have ht : Tendsto line (𝓝 0) (𝓝 a) := by
    have h := (hline 0).continuousAt.tendsto
    rw [show line 0 = a by simp [line]] at h
    exact h
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hg.and hi))
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : HasDerivAt (g ∘ line) 0 z := by
    obtain ⟨L, hL, hv⟩ := (hb (mem_ball.mp hz)).1
    rw [← hv]
    exact hL.comp_hasDerivAt z (hline z)
  obtain ⟨z, hz, hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) r from ball_mem_nhds _ hr)).and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ)).exists
  have he : (g ∘ line) z = (g ∘ line) 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun {x} hx => (hd x hx).deriv) hz (mem_ball_self hr)
  have ha : line z = a := (hb (mem_ball.mp hz)).2 (by simpa [line] using he)
  have hv : z • v = 0 := add_left_cancel (show a + z • v = a + 0 by
    rw [add_zero]; exact ha)
  exact (smul_eq_zero.mp hv).resolve_left hne

end Positive
