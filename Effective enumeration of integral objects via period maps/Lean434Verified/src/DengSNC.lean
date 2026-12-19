import DengCrossing

/-! # Banach-valued removal at a simple normal crossing

Unlike `Slow.removable_product`, a single estimate strictly below the first
pole in each coordinate suffices. Division by a coordinate preserves vanishing
on every remaining hyperplane: move just that coordinate and take a limit.
-/
noncomputable section
open Filter Topology
namespace Positive.Active.Deng
variable {δ : Type*} [Fintype δ] {s : Finset δ} {x : δ → ℂ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : (δ → ℂ) → F}

theorem regular_coordinate (x : δ → ℂ) (i : δ) : RegularFactor x (fun y => y i) := by
  let a : (δ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  refine ⟨a.analyticAt _, fun _ he => ?_⟩
  change fderiv ℂ a x = 0 at he
  rw [a.hasFDerivAt.fderiv] at he
  have := DFunLike.congr_fun he (fun _ => (1 : ℂ))
  exact one_ne_zero (α := ℂ) this

/-- If a continuous function vanishes off the `i`th plane on another
coordinate plane, then it vanishes on their intersection too. -/
theorem vanishing_after_coordinate {i : δ} (hi : i ∉ s)
    (hf : AnalyticAt ℂ f x)
    (hz : ∀ᶠ y in 𝓝 x, y i ≠ 0 → (∏ j ∈ s, y j) = 0 → f y = 0) :
    ∀ᶠ y in 𝓝 x, (∏ j ∈ s, y j) = 0 → f y = 0 := by
  classical
  filter_upwards [hf.eventually_analyticAt, hz.eventually_nhds] with y hy he hzero
  by_cases h : y i = 0
  · let l (t : ℂ) := y + t • Pi.single i (1 : ℂ)
    have hl : Tendsto l (𝓝[≠] (0 : ℂ)) (𝓝 y) := by
      have hc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
      simpa [l] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    have hv : (f ∘ l) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
      filter_upwards [hl.eventually he, self_mem_nhdsWithin] with t ht hne
      refine ht (by simpa [l, h] using (show t ≠ 0 from hne)) ?_
      refine Eq.trans (Finset.prod_congr rfl ?_) hzero
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [l, hji]
    exact tendsto_nhds_unique (hy.continuousAt.tendsto.comp hl)
      (tendsto_const_nhds.congr' hv.symm)
  exact he.self_of_nhds h hzero

/-- Successive analytic division for a reduced coordinate product, with
agreement required only on the original complement. -/
theorem extend_of_coordinate_smul
    (ha : AnalyticAt ℂ (fun y => (∏ i ∈ s, y i) • f y) x) :
    ∃ g, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y : δ → ℂ | (∏ i ∈ s, y i) ≠ 0}] x] f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨f, by simpa using ha, .rfl⟩
  | @insert i s hi ih =>
    let u (y : δ → ℂ) := (∏ j ∈ s, y j) • f y
    have hc : AnalyticAt ℂ (fun y => y i • u y) x := by
      simpa only [Finset.prod_insert hi, mul_smul, u] using ha
    obtain ⟨g,hg,he⟩ : ∃ g, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y : δ → ℂ | y i ≠ 0}] x] u := by
      by_cases h : x i = 0
      · exact extend_of_analyticAt_smul (regular_coordinate x i).1 h
          ((regular_coordinate x i).2 h) hc
      refine ⟨fun y => (y i)⁻¹ • (y i • u y), ((regular_coordinate x i).1.inv h).smul hc, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using inv_smul_smul₀ (show y i ≠ 0 from hy) _
    have hz : ∀ᶠ y in 𝓝 x, (∏ j ∈ s, y j) = 0 → g y = 0 := by
      apply vanishing_after_coordinate hi hg
      filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy hn hz
      rw [hy hn]; simp [u, hz]
    let v (y : δ → ℂ) := (∏ j ∈ s, y j)⁻¹ • g y
    have hv : AnalyticAt ℂ (fun y => (∏ j ∈ s, y j) • v y) x := by
      apply hg.congr
      filter_upwards [hz] with y hy
      by_cases h : (∏ j ∈ s, y j) = 0
      · simp [v, h, hy h]
      simp [v, smul_inv_smul₀ h]
    obtain ⟨w,hw,hwv⟩ := ih hv
    refine ⟨w, hw, eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp he, eventually_nhdsWithin_iff.mp hwv]
      with y hy hy' hn
    change (∏ j ∈ insert i s, y j) ≠ 0 at hn
    rw [Finset.prod_insert hi] at hn
    have hi' := left_ne_zero_of_mul hn
    have hs' := right_ne_zero_of_mul hn
    rw [hy' hs']
    dsimp only [v]
    rw [hy hi']
    exact inv_smul_smul₀ hs' _

/-- Simultaneous removal in all coordinate directions from a single sub-polar bound. -/
theorem removable_snc_of_rpow
    (hf : ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ i ∈ s, y i) ≠ 0}] x, AnalyticAt ℂ f y)
    {ε C : ℝ} (hε : ε < 1)
    (hb : ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ i ∈ s, y i) ≠ 0}] x,
       ‖f y‖ ≤ C * ‖∏ i ∈ s, y i‖ ^ (-ε)) :
    ∃ g, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y : δ → ℂ | (∏ i ∈ s, y i) ≠ 0}] x] f := by
  have h := (regular_product (s := s) (q := fun i (y : δ → ℂ) => y i)
    (fun i _ => regular_coordinate x i)).1
  exact extend_of_coordinate_smul (analyticAt_smul_of_rpow h hf hε hb)

#print axioms removable_snc_of_rpow
end Positive.Active.Deng
end
