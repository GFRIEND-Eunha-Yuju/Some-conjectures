import JointRate

namespace Smith.J
open Filter Topology

/-- Choose the truncation scale first, then the Fourier error, and finally
let the length of the sum tend to infinity. -/
theorem decay_limit (h b : ℕ) (hb : 0 < b) (F : ℕ → ℂ) (M : ℝ)
    (est : ∀ s : ℕ, 100*h < K s → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ‖F k‖ ≤ 2*(B k:ℝ)*L k/N k + 3*(100/(G k:ℝ) +
        100*(Q s k:ℝ)*G k*Real.sqrt (1/(L k:ℝ)+(2*(A k:ℝ))*L k/U s k)) +
        2*(M/K s) + 100*(K s:ℝ)^2*b*ε^2) :
    Tendsto F atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ' : 0 < δ/4 := by positivity
  have hM : Tendsto (fun s => M/(K s:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp growK)
  obtain ⟨s, hs, hsmall⟩ := ((growK.eventually (eventually_gt_atTop (100*h))).and
    (hM.eventually (gt_mem_nhds hδ'))).exists
  change M/(K s:ℝ) < δ/4 at hsmall
  have hconst : 0 < 100*(K s:ℝ)^2*b := by unfold K; positivity
  let ε := Real.sqrt (δ/4/(100*(K s:ℝ)^2*b))
  have he : 0 < ε := Real.sqrt_pos.2 (div_pos hδ' hconst)
  have hev : 100*(K s:ℝ)^2*b*ε^2 = δ/4 := by
    unfold ε
    rw [Real.sq_sqrt (div_pos hδ' hconst).le, mul_div_cancel₀ _ hconst.ne']
  filter_upwards [est s hs ε he, (rate s).eventually (gt_mem_nhds hδ')] with k hk hr
  rw [dist_zero_right]
  rw [hev] at hk
  linarith

end Smith.J
