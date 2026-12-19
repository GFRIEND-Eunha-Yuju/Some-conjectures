import GenusAdaptedRows40

/-! # Holomorphic interpolation for a pair of complementary readouts -/
open Filter Topology Module OAI.NumberTheory.Transcendence.Analytic
set_option autoImplicit false

namespace Positive.Active.Higgs.Plucker.Transverse

/-- Simultaneously impose zero upper readings and the prescribed complementary
readings. Only injectivity at the interpolation point is needed. -/
theorem interpolate_pair {n k d b : ℕ} {U : Cn n → Submodule ℂ (Cn k)}
    (R : Cn k →ₗ[ℂ] Cn b) (Y : Cn k →ₗ[ℂ] Cn (d-b)) {x : Cn n}
    (h : HasColumns U d x) (hbd : b ≤ d)
    (hi : ∀ v ∈ U x, R v = 0 → Y v = 0 → v = 0) (u : Cn (d-b)) :
    ∃ f : Cn n → Cn k, AnalyticAt ℂ f x ∧
      ∀ᶠ t in 𝓝 x, f t ∈ U t ∧ R (f t) = 0 ∧ Y (f t) = u := by
  let e : (Cn b × Cn (d-b)) ≃ₗ[ℂ] Cn d := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod]
    simp only [Cn, finrank_pi, Fintype.card_fin]
    exact Nat.add_sub_of_le hbd)
  let L := e.toLinearMap.comp (R.prod Y)
  have hL (v : Cn k) (hv : v ∈ U x) (hz : L v = 0) : v = 0 := by
    have hp : (R v, Y v) = (0 : Cn b × Cn (d-b)) := e.map_eq_zero_iff.mp hz
    exact hi v hv (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  obtain ⟨f,hf,he⟩ := h.interpolate L hL (e (0,u))
  refine ⟨f,hf,?_⟩
  filter_upwards [he] with t ht
  have hp : (R (f t), Y (f t)) = (0,u) := e.injective ht.2
  exact ⟨ht.1,congrArg Prod.fst hp,congrArg Prod.snd hp⟩

/-- A pointwise choice of normalized vectors agrees near `x` with the
analytic interpolant by uniqueness. No regularity of the choice is assumed. -/
theorem analytic_pair {n k d b : ℕ} {U : Cn n → Submodule ℂ (Cn k)}
    (R : Cn k →ₗ[ℂ] Cn b) (Y : Cn k →ₗ[ℂ] Cn (d-b)) {x : Cn n}
    (h : HasColumns U d x) (hbd : b ≤ d) (u : Cn (d-b)) (v : Cn n → Cn k)
    (hv : ∀ᶠ t in 𝓝 x, (∀ w ∈ U t, R w = 0 → Y w = 0 → w = 0) ∧
      v t ∈ U t ∧ R (v t) = 0 ∧ Y (v t) = u) : AnalyticAt ℂ v x := by
  obtain ⟨f,hf,he⟩ := interpolate_pair R Y h hbd hv.self_of_nhds.1 u
  apply hf.congr
  filter_upwards [he,hv] with t ht ht'
  apply sub_eq_zero.mp
  apply ht'.1 _ ((U t).sub_mem ht.1 ht'.2.1)
  · rw [map_sub,ht.2.1,ht'.2.2.1,sub_self]
  · rw [map_sub,ht.2.2,ht'.2.2.2,sub_self]

end Positive.Active.Higgs.Plucker.Transverse
