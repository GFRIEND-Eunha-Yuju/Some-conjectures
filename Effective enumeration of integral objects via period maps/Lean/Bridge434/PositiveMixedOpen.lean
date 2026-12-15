import PositiveFlatOpen

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Filter Topology
open scoped Classical

namespace Positive

variable {r : Type}

noncomputable def mixedExp (J : Set r) (z : r → ℂ) : r → ℂ :=
  fun i => if i ∈ J then qexp z i else z i

theorem mixedExp_eq_iff {J : Set r} {z w : r → ℂ} :
    mixedExp J z = mixedExp J w ↔
      (∀ i ∈ J, ∃ k : ℤ, z i = w i + k) ∧ ∀ i ∉ J, z i = w i := by
  have he (i : r) : qexp z i = qexp w i ↔ ∃ k : ℤ, z i = w i + k := by
    rw [qexp_apply, qexp_apply, Complex.exp_eq_exp_iff_exists_int]
    apply exists_congr
    intro k
    rw [mul_comm (k : ℂ), ← mul_add]
    exact mul_right_inj' (by simp [Real.pi_ne_zero])
  constructor
  · intro h
    exact ⟨fun i hi => (he i).mp (by simpa only [mixedExp, if_pos hi] using congrFun h i),
      fun i hi => by simpa only [mixedExp, if_neg hi] using congrFun h i⟩
  · rintro ⟨ha, hb⟩
    funext i
    by_cases hi : i ∈ J
    · simpa only [mixedExp, if_pos hi] using (he i).mpr (ha i hi)
    · simpa only [mixedExp, if_neg hi] using hb i hi

variable [Fintype r]

theorem mixedExp_analytic (J : Set r) (z : r → ℂ) : AnalyticAt ℂ (mixedExp J) z := by
  rw [analyticAt_pi_iff]
  intro i
  by_cases hi : i ∈ J
  · simpa only [mixedExp, if_pos hi, Function.comp_def] using
      (analyticAt_pi_iff.mp (analytic_qexp z) i)
  · simp only [mixedExp, if_neg hi, Function.comp_def]
    exact (ContinuousLinearMap.proj i : (r → ℂ) →L[ℂ] ℂ).analyticAt z

theorem mixedExp_continuous (J : Set r) : Continuous (mixedExp J) :=
  continuous_iff_continuousAt.mpr fun z => (mixedExp_analytic J z).continuousAt

theorem mixedExp_map_nhds (J : Set r) (z : r → ℂ) :
    Filter.map (mixedExp J) (𝓝 z) = 𝓝 (mixedExp J z) := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := Complex.two_pi_I_ne_zero
  have d : HasFDerivAt (𝕜 := ℂ) (mixedExp J) (ContinuousLinearMap.pi (fun j =>
      if j ∈ J then qexp z j • (c • ContinuousLinearMap.proj j)
      else ContinuousLinearMap.proj j)) z := by
    apply hasFDerivAt_pi.mpr
    intro j
    by_cases hj : j ∈ J
    · simp only [mixedExp, if_pos hj, Function.comp_def]
      exact ((c • ContinuousLinearMap.proj j : (r → ℂ) →L[ℂ] ℂ).hasFDerivAt).cexp (x := z)
    · simp only [mixedExp, if_neg hj, Function.comp_def]
      exact (ContinuousLinearMap.proj j : (r → ℂ) →L[ℂ] ℂ).hasFDerivAt
  apply (mixedExp_analytic J z).hasStrictFDerivAt.map_nhds_eq_of_surj
  rw [d.fderiv]
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨fun j => if j ∈ J then c⁻¹ * ((qexp z j)⁻¹ * y j) else y j, ?_⟩
  funext j
  have hn : qexp z j ≠ 0 := Complex.exp_ne_zero _
  by_cases hj : j ∈ J <;> simp [hj, hc, hn, mul_inv_cancel_left₀]

theorem mixedExp_open (J : Set r) : IsOpenMap (mixedExp J) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  rw [← mixedExp_map_nhds J z]
  exact Filter.mem_map.mpr (mem_of_superset (hU.mem_nhds hz)
    (fun y hy => ⟨y, hy, rfl⟩))

end Positive

#print axioms Positive.mixedExp_eq_iff
#print axioms Positive.mixedExp_continuous
#print axioms Positive.mixedExp_open
