import DengRemovable

/-! # Removing a zero-weight singularity at a crossing

For every positive integral power of the section, multiplication by the *same*
boundary equation produces an analytic function. If `u = Q f^n`, then
`u² = Q (Q f^(2n))`. This identity persists across the boundary, so `u` vanishes
on every remaining branch. Divide by one smooth equation and repeat, retaining
all powers on the original punctured neighbourhood. This works even for
repeated factors and tangent branches; no transversality is needed.
-/
noncomputable section
open Filter Topology
namespace Positive.Active.Deng

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {x : E} {p f g : E → ℂ} {s : Finset ι} {q : ι → E → ℂ}

omit [FiniteDimensional ℂ E] in
/-- Identity on the complement of any nonzero analytic germ suffices. -/
theorem analytic_eq_of_off (hp : AnalyticAt ℂ p x) (hne : ∃ᶠ y in 𝓝 x, p y ≠ 0)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : f =ᶠ[𝓝[{y | p y ≠ 0}] x] g) : f =ᶠ[𝓝 x] g := by
  have hall := hp.eventually_analyticAt.and (hf.eventually_analyticAt.and
    (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he)))
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp hall
  obtain ⟨z, hz, hz'⟩ := (hne.and_eventually (Metric.ball_mem_nhds x hr)).exists
  have hzball : z ∈ Metric.ball x r := hz'
  have hez : f =ᶠ[𝓝 z] g := by
    filter_upwards [(hu hzball).1.continuousAt.eventually_ne hz,
      Metric.isOpen_ball.mem_nhds hzball] with y hy hby
    exact (hu hby).2.2.2 hy
  have ha : AnalyticOnNhd ℂ f (Metric.ball x r) := fun _ hy => (hu hy).2.1
  have hb : AnalyticOnNhd ℂ g (Metric.ball x r) := fun _ hy => (hu hy).2.2.1
  have eq := ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_ball x r).isPreconnected hzball hez
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy using eq hy

/-- A smooth branch through the centre, or a factor invertible there. -/
def RegularFactor (x : E) (a : E → ℂ) : Prop :=
  AnalyticAt ℂ a x ∧ (a x = 0 → fderiv ℂ a x ≠ 0)

omit [FiniteDimensional ℂ E] in
theorem RegularFactor.nonzero (hp : RegularFactor x p) : ∃ᶠ y in 𝓝 x, p y ≠ 0 := by
  by_contra h
  have hz : p =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [not_frequently.mp h] with y hy using not_ne_iff.mp hy
  have hc : HasFDerivAt (fun _ : E => (0 : ℂ)) (0 : E →L[ℂ] ℂ) x := hasFDerivAt_const _ _
  exact hp.2 hz.self_of_nhds (hc.congr_of_eventuallyEq hz).fderiv

omit [FiniteDimensional ℂ E] in
theorem regular_product (hq : ∀ i ∈ s, RegularFactor x (q i)) :
    AnalyticAt ℂ (fun y => ∏ i ∈ s, q i y) x ∧ ∃ᶠ y in 𝓝 x, (∏ i ∈ s, q i y) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | @insert i s hi ih =>
    have h₁ := hq i (Finset.mem_insert_self _ _)
    obtain ⟨h₂,h₂'⟩ := ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi]
    refine ⟨h₁.1.mul h₂, ?_⟩
    by_contra hn
    apply h₂'
    have he : (fun y => ∏ j ∈ s, q j y) =ᶠ[𝓝[{y | q i y ≠ 0}] x] fun _ => 0 := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [not_frequently.mp hn] with y hy hny
      exact (mul_eq_zero.mp (not_ne_iff.mp hy)).resolve_left hny
    exact (analytic_eq_of_off h₁.1 h₁.nonzero h₂ analyticAt_const he).mono
      fun _ hy => not_ne_iff.mpr hy

/-- Division by a regular factor when the numerator vanishes along its zero set. -/
theorem RegularFactor.divide (hp : RegularFactor x p) (hf : AnalyticAt ℂ f x)
    (hz : ∀ᶠ y in 𝓝 x, p y = 0 → f y = 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y | p y ≠ 0}] x] fun y => f y / p y := by
  by_cases h : p x = 0
  · apply extend_of_analyticAt_smul hp.1 h (hp.2 h)
    apply hf.congr
    filter_upwards [hz] with y hy
    by_cases hn : p y = 0
    · simp [hn, hy hn]
    simp [smul_eq_mul, mul_div_cancel₀ _ hn]
  exact ⟨_, hf.div hp.1 h, .rfl⟩

/-- Cancel a finite product without losing agreement on the initial punctured germ. -/
theorem remove_factors (hp : AnalyticAt ℂ p x) (hne : ∃ᶠ y in 𝓝 x, p y ≠ 0)
    (hq : ∀ i ∈ s, RegularFactor x (q i))
    (hoff : ∀ᶠ y in 𝓝[{y | p y ≠ 0}] x, ∀ i ∈ s, q i y ≠ 0)
    (hpow : ∀ n : ℕ, 0 < n → ∃ g : E → ℂ, AnalyticAt ℂ g x ∧
      g =ᶠ[𝓝[{y | p y ≠ 0}] x] fun y => (∏ i ∈ s, q i y) * f y ^ n) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y | p y ≠ 0}] x] f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hpow 1 one_pos
  | @insert i s hi ih =>
    have ha := (regular_product hq).1
    have hh := hq i (Finset.mem_insert_self _ _)
    apply ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))
      (hoff.mono fun _ hy j hj => hy j (Finset.mem_insert_of_mem hj))
    intro n hn
    obtain ⟨u, hu, he⟩ := hpow n hn
    obtain ⟨v, hv, he'⟩ := hpow (n+n) (Nat.add_pos_left hn _)
    have hid : (fun y => u y * u y) =ᶠ[𝓝 x]
        fun y => (∏ j ∈ insert i s, q j y) * v y := by
      apply analytic_eq_of_off hp hne (hu.mul hu) (ha.mul hv)
      filter_upwards [he, he'] with y hy hy'
      simp only [Pi.mul_apply, hy, hy', pow_add]; ring
    have hz : ∀ᶠ y in 𝓝 x, q i y = 0 → u y = 0 := by
      filter_upwards [hid] with y hy hzero
      rw [Finset.prod_insert hi, hzero, zero_mul, zero_mul] at hy
      exact mul_self_eq_zero.mp hy
    obtain ⟨g, hg, hg'⟩ := hh.divide hu hz
    refine ⟨g, hg, ?_⟩
    filter_upwards [hoff, he, (eventually_nhdsWithin_iff.mp hg').filter_mono
      nhdsWithin_le_nhds] with y hy hey hgy
    have hny := hy i (Finset.mem_insert_self _ _)
    rw [hgy hny, hey, Finset.prod_insert hi, mul_assoc, mul_div_cancel_left₀ _ hny]

/-- A scalar zero-weight section has a joint extension at an arbitrary finite
crossing of smooth hypersurfaces. The section is only required to be holomorphic
off the union, with a single slow bound for the product equation. -/
theorem Slow.removable_product
    (h : Slow (𝓝[{y | (∏ i ∈ s, q i y) ≠ 0}] x)
      (fun y => ‖∏ i ∈ s, q i y‖) (fun y => ‖f y‖))
    (hq : ∀ i ∈ s, RegularFactor x (q i))
    (hf : ∀ᶠ y in 𝓝[{y | (∏ i ∈ s, q i y) ≠ 0}] x, AnalyticAt ℂ f y) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y | (∏ i ∈ s, q i y) ≠ 0}] x] f := by
  let p (y : E) := ∏ i ∈ s, q i y
  obtain ⟨hp,hne⟩ := regular_product hq
  have hoff : ∀ᶠ y in 𝓝[{y | p y ≠ 0}] x, p y ≠ 0 := self_mem_nhdsWithin
  apply remove_factors hp hne hq (hoff.mono fun _ hy => Finset.prod_ne_zero_iff.mp hy)
  intro n hn
  have hs : Slow (𝓝[{y | p y ≠ 0}] x) (norm ∘ p) (fun y => ‖f y ^ n‖) := by
    induction n, hn using Nat.le_induction with
    | base => simp only [pow_one]; exact h
    | succ n _ ih =>
      simp only [pow_succ, norm_mul]
      exact ih.mul h (hoff.mono fun _ hy => norm_pos_iff.mpr hy)
        (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
  obtain ⟨C, -, hb⟩ := hs (1/2) (by norm_num)
  exact ⟨_, analyticAt_smul_of_rpow hp (hf.mono fun y hy => hy.pow n)
    (show (1 : ℝ) / 2 < 1 by norm_num) (C := C) hb, .rfl⟩

#print axioms Slow.removable_product
end Positive.Active.Deng
end
