import Q478.LegendreFibers

/-!
# Local lifts of the complex Legendre invariant (Example 5.2)

The modular coordinate used here is `E₄³/Δ`, normalized to have critical values
0 and 1728. We work on the upper half-plane and in its complex coordinate chart.
-/

noncomputable section

open Set Filter Topology UpperHalfPlane ModularForm EisensteinSeries Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups UpperHalfPlane

namespace Q478.Twelve.LegendrePeriod

/-- The classical modular invariant on the upper half-plane. -/
def modularJ (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

private def A : ℂ → ℂ := ⇑E₄ ∘ ofComplex
private def B : ℂ → ℂ := ⇑E₆ ∘ ofComplex
private def delta : ℂ → ℂ := discriminant ∘ ofComplex
private def J : ℂ → ℂ := modularJ ∘ ofComplex

private theorem J_coe (z : ℍ) : J z = modularJ z := by simp [J]

private theorem analytic_A : AnalyticOnNhd ℂ A upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp E₄.holo').analyticOnNhd isOpen_upperHalfPlaneSet

private theorem analytic_B : AnalyticOnNhd ℂ B upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp E₆.holo').analyticOnNhd isOpen_upperHalfPlaneSet

private theorem analytic_delta : AnalyticOnNhd ℂ delta upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').analyticOnNhd isOpen_upperHalfPlaneSet

private theorem analytic_J : AnalyticOnNhd ℂ J upperHalfPlaneSet := fun z hz ↦
  ((analytic_A z hz).pow 3).div (analytic_delta z hz) (discriminant_ne_zero _)

theorem continuous_modularJ : Continuous modularJ := by
  rw [continuous_iff_continuousAt]
  intro z
  simpa only [Function.comp_def, J_coe] using
    (analytic_J z z.im_pos).continuousAt.comp (continuous_coe.continuousAt (x := z))

/-- Invariance for the actual full modular group in Mathlib. -/
theorem modularJ_smul (g : 𝒮ℒ) (z : ℍ) : modularJ (g • z) = modularJ z := by
  have h₄ := SlashInvariantForm.slash_action_eqn'' E₄ g.property z
  have hd := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant g.property z
  change discriminant (g • z) = denom g.val z ^ (12 : ℤ) * discriminant z at hd
  change E₄ (g • z) = denom g.val z ^ (4 : ℤ) * E₄ z at h₄
  rw [modularJ, modularJ, h₄, hd]
  have hn := denom_ne_zero g.val z
  norm_num
  field_simp

private theorem reduce (z : ℍ) : ∃ g : 𝒮ℒ, g • z ∈ ModularGroup.fd := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  exact ⟨⟨mapGL ℝ g, g, rfl⟩, hg⟩

private theorem above_height {p : ℍ → Prop} (h : ∀ᶠ z in atImInfty, p z) :
    ∃ y : ℝ, ∀ z : ℍ, y ≤ z.im → p z := by
  obtain ⟨y, hy⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨y, fun z hz ↦ hy _ hz z rfl⟩

private theorem grows (R : ℝ) : ∀ᶠ z in atImInfty, R < ‖modularJ z‖ := by
  have he : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendsto_E_atImInfty (k := 4)
  have hd : Tendsto discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  filter_upwards [(hd.norm.const_mul R).eventually_lt_const (u := 1 / 2) (by norm_num),
    (he.pow 3).norm.eventually_const_lt (u := 1 / 2) (by norm_num)] with z hz hz'
  rw [modularJ, norm_div, lt_div_iff₀ (norm_pos_iff.mpr (discriminant_ne_zero z))]
  exact hz.trans hz'

/-- Truncation at the cusp controls the image of every closed invariant set. -/
theorem isClosed_image {S : Set ℍ} (hS : IsClosed S)
    (hinv : ∀ g : 𝒮ℒ, ∀ z ∈ S, g • z ∈ S) : IsClosed (modularJ '' S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨y, hy⟩ := above_height (grows (‖w‖ + 1))
  have hk := ((ModularGroup.isCompact_truncatedFundamentalDomain y).inter_right hS).image
    continuous_modularJ
  have hw' : w ∈ (modularJ '' (ModularGroup.truncatedFundamentalDomain y ∩ S))ᶜ :=
    fun h ↦ hw (image_mono inter_subset_right h)
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hw',
    (continuous_norm.tendsto w).eventually_lt_const (lt_add_one ‖w‖)] with c hc hbound
  rintro ⟨z, hz, rfl⟩
  obtain ⟨g, hg⟩ := reduce z
  have him : (g • z).im ≤ y := by
    by_contra! h
    exact (hy _ h.le).not_ge (by rw [modularJ_smul]; exact hbound.le)
  exact hc ⟨g • z, ⟨⟨hg, him⟩, hinv g z hz⟩, modularJ_smul g z⟩

theorem isOpenMap_modularJ : IsOpenMap modularJ := by
  have hp : IsPreconnected upperHalfPlaneSet := range_coe ▸ isPreconnected_range continuous_coe
  rcases analytic_J.is_constant_or_isOpen hp with ⟨c, hc⟩ | ho
  · obtain ⟨z, hz⟩ := (grows ‖c‖).exists
    rw [← J_coe, hc z z.im_pos] at hz
    exact (lt_irrefl _ hz).elim
  intro s hs
  have hh := ho (UpperHalfPlane.coe '' s) (range_coe ▸ image_subset_range _ _)
    (isOpenEmbedding_coe.isOpenMap _ hs)
  simpa only [image_image, J_coe] using hh

/-- Existence of a modular representative for every complex invariant. -/
theorem modularJ_surjective : Function.Surjective modularJ := by
  have h : IsClosed (range modularJ) := by
    rw [← image_univ]
    exact isClosed_image isClosed_univ (by simp)
  exact range_eq_univ.mp (IsClopen.eq_univ ⟨h, isOpenMap_modularJ.isOpen_range⟩
    (range_nonempty _))

/-! ## Ramanujan's identities and the branch locus -/

private def k : ℂ := 2 * Real.pi * Complex.I

private theorem k_ne : k ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private theorem delta_ne (z : ℂ) : delta z ≠ 0 := discriminant_ne_zero _

private theorem delta_eq (z : ℂ) : delta z = (A z ^ 3 - B z ^ 2) / 1728 :=
  discriminant_eq_E₄_cube_sub_E₆_sq _

private theorem dA (z : ℍ) : deriv A (z : ℂ) = k * (E2 z * A z - B z) / 3 := by
  have h := congrFun Derivative.normalizedDerivOfComplex_E₄ z
  change k⁻¹ * deriv A (z : ℂ) = (3 : ℂ)⁻¹ * (E2 z * E₄ z - E₆ z) at h
  rw [← mul_inv_cancel_left₀ k_ne (deriv A (z : ℂ)), h]
  simp only [A, B, Function.comp_apply, ofComplex_apply]
  ring

private theorem dB (z : ℍ) : deriv B (z : ℂ) = k * (E2 z * B z - A z ^ 2) / 2 := by
  have h := congrFun Derivative.normalizedDerivOfComplex_E₆ z
  change k⁻¹ * deriv B (z : ℂ) = (2 : ℂ)⁻¹ * (E2 z * E₆ z - E₄ z ^ 2) at h
  rw [← mul_inv_cancel_left₀ k_ne (deriv B (z : ℂ)), h]
  simp only [A, B, Function.comp_apply, ofComplex_apply]
  ring

private theorem dDelta (z : ℍ) : HasDerivAt delta (k * E2 z * delta z) (z : ℂ) := by
  have ha := (analytic_A z z.im_pos).differentiableAt.hasDerivAt
  have hb := (analytic_B z z.im_pos).differentiableAt.hasDerivAt
  have hd := ((ha.fun_pow 3).sub (hb.fun_pow 2)).div_const (1728 : ℂ)
  rw [dA, dB] at hd
  convert hd using 1
  · ext x
    exact delta_eq x
  · rw [delta_eq]
    norm_num
    ring

/-- Away from the two elliptic values the coordinate has nonvanishing derivative. -/
theorem modularJ_deriv_ne (z : ℍ) (h₀ : modularJ z ≠ 0) (h₁ : modularJ z ≠ 1728) :
    deriv (modularJ ∘ ofComplex) (z : ℂ) ≠ 0 := by
  rw [← J_coe] at h₀ h₁
  change A z ^ 3 / delta z ≠ 0 at h₀
  change A z ^ 3 / delta z ≠ 1728 at h₁
  have ha : A z ≠ 0 := fun h ↦ h₀ (by rw [h]; simp)
  have hb : B z ≠ 0 := by
    intro h
    apply h₁
    rw [div_eq_iff (delta_ne _), delta_eq, h]
    ring
  have hd := (((analytic_A z z.im_pos).differentiableAt.hasDerivAt.fun_pow 3).fun_div
    (dDelta z) (delta_ne z)).deriv
  rw [dA] at hd
  change deriv (fun x ↦ A x ^ 3 / delta x) (z : ℂ) ≠ 0
  rw [hd]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  have he : 3 * A z ^ 2 * (k * (E2 z * A z - B z) / 3) * delta z -
      A z ^ 3 * (k * E2 z * delta z) = -k * A z ^ 2 * B z * delta z := by ring
  rw [he]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr k_ne)
    (pow_ne_zero _ ha)) hb) (delta_ne _)) (pow_ne_zero _ (delta_ne _))

/-! ## A local lifting lemma, including ramification -/

private theorem lift_regular {f g : ℂ → ℂ} {a b : ℂ}
    (hf : AnalyticAt ℂ f a) (hf' : deriv f a ≠ 0) (hg : AnalyticAt ℂ g b)
    (he : g b = f a) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l b ∧ l b = a ∧ ∀ᶠ x in 𝓝 b, f (l x) = g x := by
  refine ⟨_, (hf.analyticAt_localInverse hf').comp_of_eq hg he, ?_, ?_⟩
  · rw [Function.comp_apply, he]
    exact (hf.hasStrictDerivAt.eventually_left_inverse hf').self_of_nhds
  · have ht : Tendsto g (𝓝 b) (𝓝 (f a)) := he ▸ hg.continuousAt
    exact ht.eventually (hf.hasStrictDerivAt.eventually_right_inverse hf')

private theorem root_unit {n : ℕ} {a : ℂ} {u : ℂ → ℂ} (hn : 0 < n)
    (hu : AnalyticAt ℂ u a) (hu₀ : u a ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧ ∀ᶠ x in 𝓝 a, r x ^ n = u x := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u a) hn
  have hw₀ : w ≠ 0 := by
    rintro rfl
    exact hu₀ (hw.symm.trans (zero_pow hn.ne'))
  have hd : deriv (fun x : ℂ ↦ x ^ n) w ≠ 0 := by
    rw [deriv_pow_field]
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hw₀)
  obtain ⟨r, hr, hrw, he⟩ := lift_regular (analyticAt_id.fun_pow n) hd hu hw.symm
  exact ⟨r, hr, hrw ▸ hw₀, he⟩

/-- Absorb each unit into the corresponding local parameter before inverting. -/
private theorem lift_ramified {n : ℕ} {a b : ℂ} {p u q v : ℂ → ℂ} (hn : 0 < n)
    (hp : AnalyticAt ℂ p a) (hp₀ : p a = 0) (hp' : deriv p a ≠ 0)
    (hu : AnalyticAt ℂ u a) (hu₀ : u a ≠ 0)
    (hq : AnalyticAt ℂ q b) (hq₀ : q b = 0) (hv : AnalyticAt ℂ v b) (hv₀ : v b ≠ 0) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l b ∧ l b = a ∧
      ∀ᶠ x in 𝓝 b, p (l x) ^ n * u (l x) = q x ^ n * v x := by
  obtain ⟨r, hr, hr₀, hru⟩ := root_unit hn hu hu₀
  obtain ⟨s, hs, _, hsv⟩ := root_unit hn hv hv₀
  have hd : deriv (fun x ↦ p x * r x) a ≠ 0 := by
    rw [(hp.differentiableAt.hasDerivAt.fun_mul hr.differentiableAt.hasDerivAt).deriv,
      hp₀, zero_mul, add_zero]
    exact mul_ne_zero hp' hr₀
  obtain ⟨l, hl, hlb, he⟩ := lift_regular (hp.fun_mul hr) hd (hq.fun_mul hs)
    (by simp only [hq₀, hp₀, zero_mul])
  refine ⟨l, hl, hlb, ?_⟩
  have ht : Tendsto l (𝓝 b) (𝓝 a) := hlb ▸ hl.continuousAt
  filter_upwards [ht.eventually hru, hsv, he] with x hx hy hz
  rw [← hx, ← hy, ← mul_pow, ← mul_pow, hz]

private def den (x : ℂ) := x ^ 2 * (1 - x) ^ 2
private def cubic (x : ℂ) := 1 - x + x ^ 2
private def quad (x : ℂ) := (x + 1) * (x - 2) * (2 * x - 1)

private theorem analytic_den (x : ℂ) : AnalyticAt ℂ den x := by unfold den; fun_prop
private theorem analytic_cubic (x : ℂ) : AnalyticAt ℂ cubic x := by unfold cubic; fun_prop
private theorem analytic_quad (x : ℂ) : AnalyticAt ℂ quad x := by unfold quad; fun_prop

private theorem den_ne {t : ℂ} (ht : t ≠ 0) (ht' : t ≠ 1) : den t ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (sub_ne_zero.mpr ht'.symm))

private theorem legendre_zero (x : ℂ) : Branch.legendreJ x = cubic x ^ 3 * (256 / den x) := by
  change 256 * cubic x ^ 3 / den x = _
  ring

private theorem legendre_1728 {x : ℂ} (hx : den x ≠ 0) :
    Branch.legendreJ x - 1728 = quad x ^ 2 * (64 / den x) := by
  rw [legendre_zero]
  field_simp
  unfold den cubic quad
  ring

private theorem J_zero (x : ℂ) : J x = A x ^ 3 * (delta x)⁻¹ := div_eq_mul_inv _ _

private theorem J_1728 (x : ℂ) : J x - 1728 = B x ^ 2 * (delta x)⁻¹ := by
  rw [J_zero, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have := delta_ne x
  field_simp
  rw [delta_eq]
  ring

private theorem not_both_zero {z : ℂ} (ha : A z = 0) (hb : B z = 0) : False :=
  delta_ne z (by rw [delta_eq, ha, hb]; norm_num)

private theorem lift_germ_zero {t : ℂ} (hd : den t ≠ 0) (z : ℍ)
    (he : modularJ z = Branch.legendreJ t) (h₀ : modularJ z = 0) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l t ∧ l t = z ∧
      ∀ᶠ x in 𝓝 t, J (l x) = Branch.legendreJ x := by
  have hu := (analytic_delta z z.im_pos).inv (delta_ne z)
  have hu₀ := inv_ne_zero (delta_ne z)
  have ha : A z = 0 := by
    have h := (J_coe z).trans h₀
    rw [J_zero, mul_eq_zero] at h
    by_contra h'
    exact pow_ne_zero _ h' (h.resolve_right hu₀)
  have ha' : deriv A (z : ℂ) ≠ 0 := by
    have hb : B z ≠ 0 := not_both_zero ha
    rw [dA, ha, mul_zero, zero_sub]
    exact div_ne_zero (mul_ne_zero k_ne (neg_ne_zero.mpr hb)) (by norm_num)
  have hv : AnalyticAt ℂ (fun x ↦ 256 / den x) t :=
    analyticAt_const.fun_div (analytic_den t) hd
  have hv₀ : 256 / den t ≠ 0 := div_ne_zero (by norm_num) hd
  have hq : cubic t = 0 := by
    have h := he.symm.trans h₀
    rw [legendre_zero, mul_eq_zero] at h
    by_contra h'
    exact pow_ne_zero _ h' (h.resolve_right hv₀)
  obtain ⟨l, hl, hlz, h⟩ := lift_ramified (n := 3) (p := A) (u := fun x ↦ (delta x)⁻¹)
    (q := cubic) (v := fun x ↦ 256 / den x) (by decide) (analytic_A z z.im_pos)
    ha ha' hu hu₀ (analytic_cubic t) hq hv hv₀
  refine ⟨l, hl, hlz, ?_⟩
  filter_upwards [h] with x hx
  exact (J_zero _).trans (hx.trans (legendre_zero x).symm)

private theorem lift_germ_1728 {t : ℂ} (hd : den t ≠ 0) (z : ℍ)
    (he : modularJ z = Branch.legendreJ t) (h₁ : modularJ z = 1728) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l t ∧ l t = z ∧
      ∀ᶠ x in 𝓝 t, J (l x) = Branch.legendreJ x := by
  have hu := (analytic_delta z z.im_pos).inv (delta_ne z)
  have hu₀ := inv_ne_zero (delta_ne z)
  have hb : B z = 0 := by
    have h := sub_eq_zero.mpr ((J_coe z).trans h₁)
    rw [J_1728, mul_eq_zero] at h
    by_contra h'
    exact pow_ne_zero _ h' (h.resolve_right hu₀)
  have hb' : deriv B (z : ℂ) ≠ 0 := by
    have ha : A z ≠ 0 := fun h ↦ not_both_zero h hb
    rw [dB, hb, mul_zero, zero_sub]
    exact div_ne_zero (mul_ne_zero k_ne (neg_ne_zero.mpr (pow_ne_zero _ ha))) two_ne_zero
  have hv : AnalyticAt ℂ (fun x ↦ 64 / den x) t :=
    analyticAt_const.fun_div (analytic_den t) hd
  have hv₀ : 64 / den t ≠ 0 := div_ne_zero (by norm_num) hd
  have hq : quad t = 0 := by
    have h := sub_eq_zero.mpr (he.symm.trans h₁)
    rw [legendre_1728 hd, mul_eq_zero] at h
    by_contra h'
    exact pow_ne_zero _ h' (h.resolve_right hv₀)
  obtain ⟨l, hl, hlz, h⟩ := lift_ramified (n := 2) (p := B) (u := fun x ↦ (delta x)⁻¹)
    (q := quad) (v := fun x ↦ 64 / den x) (by decide) (analytic_B z z.im_pos)
    hb hb' hu hu₀ (analytic_quad t) hq hv hv₀
  refine ⟨l, hl, hlz, ?_⟩
  filter_upwards [h, (analytic_den t).continuousAt.eventually_ne hd] with x hx hdx
  exact sub_left_inj.mp ((J_1728 _).trans (hx.trans (legendre_1728 hdx).symm))

private theorem analytic_legendreJ {t : ℂ} (hd : den t ≠ 0) :
    AnalyticAt ℂ Branch.legendreJ t :=
  (analyticAt_const.fun_mul ((analytic_cubic t).fun_pow 3)).fun_div (analytic_den t) hd

/-- Even over the elliptic points one can choose the lift through *any* prescribed
representative. The matching orders are three at zero and two at 1728. -/
theorem lift_germ {t : ℂ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (z : ℍ) (he : modularJ z = Branch.legendreJ t) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l t ∧ l t = z ∧
      ∀ᶠ x in 𝓝 t, modularJ (ofComplex (l x)) = Branch.legendreJ x := by
  have hd := den_ne ht ht'
  change ∃ l : ℂ → ℂ, AnalyticAt ℂ l t ∧ l t = z ∧
    ∀ᶠ x in 𝓝 t, J (l x) = Branch.legendreJ x
  by_cases h₀ : modularJ z = 0
  · exact lift_germ_zero hd z he h₀
  by_cases h₁ : modularJ z = 1728
  · exact lift_germ_1728 hd z he h₁
  exact lift_regular (f := J) (analytic_J z z.im_pos) (modularJ_deriv_ne z h₀ h₁)
    (analytic_legendreJ hd) ((J_coe z).trans he).symm

/-! ## An open cover of the elliptic locus by analytic charts -/

/-- A holomorphic map into the upper half-plane on an open parameter set.
The coordinate identity uses the actual invariant, with no orbit condition imposed. -/
structure Chart where
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  valid : ∀ t ∈ domain, t ≠ 0 ∧ t ≠ 1
  lift : ℂ → ℍ
  analytic : AnalyticOnNhd ℂ (fun t ↦ (lift t : ℂ)) domain
  equation : ∀ t ∈ domain, modularJ (lift t) = Branch.legendreJ t

/-- An open chart with any chosen center in the correct modular fiber. -/
theorem exists_chart_through {t : ℂ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (z : ℍ) (he : modularJ z = Branch.legendreJ t) :
    ∃ C : Chart, t ∈ C.domain ∧ C.lift t = z := by
  obtain ⟨l, hl, hlz, h⟩ := lift_germ ht ht' z he
  have him : ∀ᶠ x in 𝓝 t, 0 < (l x).im :=
    (Complex.continuous_im.continuousAt.comp hl.continuousAt).eventually_const_lt
      (by change 0 < (l t).im; rw [hlz]; exact z.im_pos)
  have hp : ∀ᶠ x in 𝓝 t, (x ≠ 0 ∧ x ≠ 1) ∧ AnalyticAt ℂ l x ∧ 0 < (l x).im ∧
      modularJ (ofComplex (l x)) = Branch.legendreJ x :=
    ((eventually_ne_nhds ht).and (eventually_ne_nhds ht')).and
      (hl.eventually_analyticAt.and (him.and h))
  obtain ⟨U, hU, ho, htU⟩ := mem_nhds_iff.mp hp
  refine ⟨⟨U, ho, fun x hx ↦ (hU hx).1, fun x ↦ ofComplex (l x), ?_,
    fun x hx ↦ (hU hx).2.2.2⟩, htU, ?_⟩
  · intro x hx
    apply (hU hx).2.1.congr
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (ofComplex_apply_of_im_pos (hU hy).2.2.1) ▸ rfl
  · simp [hlz]

theorem exists_chart {t : ℂ} (ht : t ≠ 0) (ht' : t ≠ 1) : ∃ C : Chart, t ∈ C.domain := by
  obtain ⟨z, hz⟩ := modularJ_surjective (Branch.legendreJ t)
  obtain ⟨C, hC, _⟩ := exists_chart_through ht ht' z hz
  exact ⟨C, hC⟩

theorem chart_cover : (⋃ C : Chart, C.domain) = {t : ℂ | (legendreCurve t).IsElliptic} := by
  ext t
  rw [mem_iUnion, mem_ofPred_eq, legendreCurve_isElliptic_iff]
  exact ⟨fun ⟨C, h⟩ ↦ C.valid _ h, fun h ↦ exists_chart h.1 h.2⟩

theorem Chart.fibers (C : Chart) (z : ℍ) :
    {t ∈ C.domain | C.lift t = z}.Finite ∧ {t ∈ C.domain | C.lift t = z}.ncard ≤ 6 ∧
    IsDiscrete {t ∈ C.domain | C.lift t = z} := by
  have h : {t ∈ C.domain | C.lift t = z} ⊆ legendreFiber (modularJ z) := by
    rintro t ⟨ht, rfl⟩
    exact ⟨(C.valid t ht).1, (C.valid t ht).2, (C.equation t ht).symm⟩
  have hf := legendreFiber_finite (modularJ z)
  exact ⟨hf.subset h, (ncard_le_ncard h hf).trans (legendreFiber_ncard_le _),
    (hf.subset h).isDiscrete⟩

/-! ## Separation of orbits, starting at the cusp -/

/-- A point of the modular quotient. -/
def orbit (z : ℍ) : Quotient (MulAction.orbitRel 𝒮ℒ ℍ) := Quotient.mk (MulAction.orbitRel 𝒮ℒ ℍ) z

theorem orbit_eq_iff {z w : ℍ} : orbit z = orbit w ↔ ∃ g : 𝒮ℒ, g • w = z :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

private theorem orbit_smul (g : 𝒮ℒ) (z : ℍ) : orbit (g • z) = orbit z :=
  orbit_eq_iff.mpr ⟨g, rfl⟩

private theorem locally_injective {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) : ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn f U := by
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp (hf.hasStrictDerivAt.eventually_left_inverse hd)
  exact ⟨U, ho, hz, LeftInvOn.injOn (fun _ hx ↦ hU hx)⟩

/-- The reciprocal invariant in the cusp coordinate, regular at q = 0. -/
private def reciprocal (q : ℂ) : ℂ :=
  cuspFunction 1 discriminant q / (cuspFunction 1 E₄ q) ^ 3

private theorem reciprocal_regular : AnalyticAt ℂ reciprocal 0 ∧ deriv reciprocal 0 = 1 := by
  have hd : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have ha := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have ha₀ : cuspFunction 1 E₄ 0 = 1 := by
    simpa [qExpansion_coeff] using E_qExpansion_coeff_zero (k := 4) (by decide) (by decide)
  have hd₀ := discriminant_isZeroAtImInfty.cuspFunction_apply_zero one_pos
  have hd₁ : deriv (cuspFunction 1 discriminant) 0 = 1 := by
    simpa [qExpansion_coeff] using discriminant_qExpansion_coeff_one
  have hne : cuspFunction 1 E₄ 0 ^ 3 ≠ 0 := by simp [ha₀]
  refine ⟨hd.fun_div (ha.fun_pow 3) hne, ?_⟩
  unfold reciprocal
  rw [(hd.differentiableAt.hasDerivAt.fun_div
    (ha.differentiableAt.hasDerivAt.fun_pow 3) hne).deriv]
  simp [hd₁, hd₀, ha₀]

private theorem reciprocal_eq (z : ℍ) :
    reciprocal (Function.Periodic.qParam 1 z) = (modularJ z)⁻¹ := by
  have hp : Function.Periodic (discriminant ∘ ofComplex) ((1 : ℝ) : ℂ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL
  rw [reciprocal, eq_cuspFunction z one_ne_zero hp, eq_cuspFunction z one_ne_zero
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL),
    modularJ, inv_div]

private theorem orbit_eq_of_q {z w : ℍ}
    (he : Function.Periodic.qParam 1 z = Function.Periodic.qParam 1 w) : orbit z = orbit w := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one,
    Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨n, hn⟩ := he
  refine orbit_eq_iff.mpr ⟨⟨mapGL ℝ (ModularGroup.T ^ n), ModularGroup.T ^ n, rfl⟩, ?_⟩
  change ModularGroup.T ^ n • w = z
  apply UpperHalfPlane.ext
  rw [ModularGroup.coe_T_zpow_smul_eq]
  apply mul_left_cancel₀ k_ne
  change k * (z : ℂ) = k * (w : ℂ) + n * k at hn
  rw [hn]
  ring

private theorem cusp_separation : ∃ y : ℝ, ∀ z w : ℍ, y ≤ z.im → y ≤ w.im →
    modularJ z = modularJ w → orbit z = orbit w := by
  obtain ⟨hf, hd⟩ := reciprocal_regular
  obtain ⟨U, ho, hu, hi⟩ := locally_injective hf (by rw [hd]; exact one_ne_zero)
  obtain ⟨y, hy⟩ := above_height ((qParam_tendsto_atImInfty one_pos).eventually (ho.mem_nhds hu))
  refine ⟨y, fun z w hz hw he ↦ orbit_eq_of_q (hi (hy z hz) (hy w hw) ?_)⟩
  rw [reciprocal_eq, reciprocal_eq, he]

/-- Values with more than one orbit in the fiber. -/
private def bad : Set ℂ := {c | ∃ z w : ℍ, modularJ z = c ∧ modularJ w = c ∧ orbit z ≠ orbit w}

private theorem bounded_bad : ∃ R : ℝ, ∀ c ∈ bad, ‖c‖ ≤ R := by
  obtain ⟨y, hy⟩ := cusp_separation
  obtain ⟨R, hR⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain y).exists_bound_of_continuousOn
    continuous_modularJ.continuousOn
  refine ⟨R, ?_⟩
  rintro c ⟨z, w, hz, hw, hne⟩
  by_contra! h
  have high (v : ℍ) (hv : modularJ v = c) : ∃ g : 𝒮ℒ, y ≤ (g • v).im := by
    obtain ⟨g, hg⟩ := reduce v
    refine ⟨g, le_of_not_gt fun h' ↦ h.not_ge ?_⟩
    simpa only [modularJ_smul, hv] using hR (g • v) ⟨hg, h'.le⟩
  obtain ⟨g, hg⟩ := high z hz
  obtain ⟨g', hg'⟩ := high w hw
  exact hne (by simpa only [orbit_smul] using hy _ _ hg hg' (by rw [modularJ_smul,
    modularJ_smul, hz, hw]))

private theorem open_bad : IsOpen bad := by
  have hc : Continuous orbit := continuous_quotient_mk' (s := MulAction.orbitRel 𝒮ℒ ℍ)
  apply isOpen_iff_forall_mem_open.mpr
  rintro c ⟨z, w, hz, hw, hne⟩
  obtain ⟨U, V, hu, hv, hzu, hwv, hd⟩ := t2_separation hne
  refine ⟨(modularJ '' (orbit ⁻¹' U)) ∩ (modularJ '' (orbit ⁻¹' V)), ?_,
    (isOpenMap_modularJ _ (hu.preimage hc)).inter (isOpenMap_modularJ _ (hv.preimage hc)),
    ⟨z, hzu, hz⟩, ⟨w, hwv, hw⟩⟩
  rintro d ⟨⟨x, hx, hxd⟩, ⟨y, hy, hyd⟩⟩
  exact ⟨x, y, hxd, hyd, fun e ↦ Set.disjoint_left.mp hd (show orbit y ∈ U from e ▸ (show orbit x ∈ U from hx)) hy⟩

/-- All orbits in nearby fibers meet an injectivity neighborhood of a regular
representative if its own fiber has one orbit. This uses cusp truncation again. -/
private theorem good_neighborhood {c : ℂ} (hc : c ∉ bad) (h₀ : c ≠ 0) (h₁ : c ≠ 1728) :
    c ∈ interior badᶜ := by
  obtain ⟨z, hz⟩ := modularJ_surjective c
  obtain ⟨U, ho, hu, hi⟩ := locally_injective (analytic_J z z.im_pos)
    (modularJ_deriv_ne z (hz ▸ h₀) (hz ▸ h₁))
  let S := {w : ℍ | ∀ g : 𝒮ℒ, ((g • w : ℍ) : ℂ) ∉ U}
  have hs : IsClosed S := by
    rw [show S = ⋂ g : 𝒮ℒ, (fun w : ℍ ↦ ((g • w : ℍ) : ℂ)) ⁻¹' Uᶜ by ext; simp [S]]
    exact isClosed_iInter fun g ↦ ho.isClosed_compl.preimage
      (continuous_coe.comp (continuous_const_smul g))
  have hcl := isClosed_image hs (by
    intro g w hw g'
    rw [← mul_smul]
    exact hw _)
  have hmiss : c ∉ modularJ '' S := by
    rintro ⟨w, hw, he⟩
    have heq : orbit z = orbit w := by_contra fun h ↦ hc ⟨z, w, hz, he, h⟩
    obtain ⟨g, hg⟩ := orbit_eq_iff.mp heq
    exact hw g (by rw [hg]; exact hu)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hcl.isOpen_compl.mem_nhds hmiss] with d hd
  rintro ⟨x, y, hx, hy, hxy⟩
  have can_move (v : ℍ) (hv : modularJ v = d) : ∃ g : 𝒮ℒ, ((g • v : ℍ) : ℂ) ∈ U := by
    by_contra! h
    exact hd ⟨v, h, hv⟩
  obtain ⟨g, hg⟩ := can_move x hx
  obtain ⟨g', hg'⟩ := can_move y hy
  have heq : g • x = g' • y := UpperHalfPlane.ext (hi hg hg' (by
    rw [J_coe, J_coe, modularJ_smul, modularJ_smul, hx, hy]))
  exact hxy (by simpa only [orbit_smul] using congrArg orbit heq)

private theorem no_bad (c : ℂ) : c ∉ bad := by
  let E : Set ℂ := {0, 1728}
  have hE : E.Countable := by simp [E]
  have hconn := (hE.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hcover : Eᶜ ⊆ interior badᶜ ∪ bad := by
    intro d hd
    simp only [E, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hd
    exact or_iff_not_imp_right.mpr fun h ↦ good_neighborhood h hd.1 hd.2
  have hgood : (Eᶜ ∩ interior badᶜ).Nonempty := by
    obtain ⟨R, hR⟩ := bounded_bad
    obtain ⟨z, hz⟩ := (grows (max R 1728)).exists
    have hn : modularJ z ∉ bad := fun h ↦ hz.not_ge ((hR _ h).trans (le_max_left _ _))
    have hb : 1728 < ‖modularJ z‖ := lt_of_le_of_lt (le_max_right _ _) hz
    have h₀ : modularJ z ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
    have h₁ : modularJ z ≠ 1728 := by intro h; rw [h] at hb; norm_num at hb
    exact ⟨_, by simp [E, h₀, h₁], good_neighborhood hn h₀ h₁⟩
  have hsub := hconn.subset_left_of_subset_union isOpen_interior open_bad
    (disjoint_compl_left.mono_left interior_subset) hcover hgood
  intro h
  obtain ⟨d, hd, hd'⟩ := (hE.dense_compl ℂ).inter_open_nonempty _ open_bad ⟨c, h⟩
  exact interior_subset (hsub hd') hd

/-- The fibers of `E₄³/Δ` are exactly modular orbits, including at 0 and 1728. -/
theorem modularJ_eq_iff {z w : ℍ} : modularJ z = modularJ w ↔ ∃ g : 𝒮ℒ, g • w = z := by
  constructor
  · intro h
    apply orbit_eq_iff.mp
    by_contra hne
    exact no_bad _ ⟨z, w, h, rfl, hne⟩
  · rintro ⟨g, rfl⟩
    exact modularJ_smul g _

/-! ## The quotient period map and its local representatives -/

/-- The modular quotient has a global topological coordinate given by the invariant. -/
def quotientJ : Quotient (MulAction.orbitRel 𝒮ℒ ℍ) ≃ₜ ℂ := by
  let f : Quotient (MulAction.orbitRel 𝒮ℒ ℍ) → ℂ := Quotient.lift modularJ
    (fun _ _ h ↦ modularJ_eq_iff.mpr (orbit_eq_iff.mp (Quotient.sound h)))
  have hb : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      exact fun _ _ h ↦ orbit_eq_iff.mpr (modularJ_eq_iff.mp h)
    · intro c
      obtain ⟨z, hz⟩ := modularJ_surjective c
      exact ⟨orbit z, hz⟩
  have hc : Continuous f := continuous_modularJ.quotient_lift _
  have ho : IsOpenMap f := IsOpenMap.of_comp (f := orbit)
    (continuous_quotient_mk' (s := MulAction.orbitRel 𝒮ℒ ℍ)) Quotient.mk_surjective isOpenMap_modularJ
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hc ho

theorem quotientJ_orbit (z : ℍ) : quotientJ (orbit z) = modularJ z := rfl

/-- Defined on the elliptic locus by the j-invariant of the Weierstrass family.
The total extension is used only for convenience in statements about open domains. -/
def period (t : ℂ) := quotientJ.symm (Branch.legendreJ t)

theorem period_curve_j (t : ℂ) [(legendreCurve t).IsElliptic] :
    quotientJ (period t) = (legendreCurve t).j := by
  rw [period, Homeomorph.apply_symm_apply, legendreCurve_j]

theorem period_fiber (p : Quotient (MulAction.orbitRel 𝒮ℒ ℍ)) :
    {t : ℂ | (legendreCurve t).IsElliptic ∧ period t = p} = legendreFiber (quotientJ p) := by
  ext t
  simp only [mem_ofPred_eq, legendreCurve_isElliptic_iff, period, legendreFiber,
    Homeomorph.symm_apply_eq, and_assoc]

theorem period_fibers (p : Quotient (MulAction.orbitRel 𝒮ℒ ℍ)) :
    {t : ℂ | (legendreCurve t).IsElliptic ∧ period t = p}.Finite ∧
    {t : ℂ | (legendreCurve t).IsElliptic ∧ period t = p}.ncard ≤ 6 := by
  rw [period_fiber]
  exact ⟨legendreFiber_finite _, legendreFiber_ncard_le _⟩

theorem Chart.projects (C : Chart) {t : ℂ} (ht : t ∈ C.domain) : orbit (C.lift t) = period t := by
  apply quotientJ.injective
  rw [quotientJ_orbit, period, Homeomorph.apply_symm_apply, C.equation t ht]

/-- This also covers arbitrary endpoints having the same invariant. -/
theorem Chart.same_orbit_iff (C D : Chart) {x y : ℂ} (hx : x ∈ C.domain) (hy : y ∈ D.domain) :
    (∃ g : 𝒮ℒ, g • C.lift x = D.lift y) ↔ Branch.legendreJ x = Branch.legendreJ y := by
  rw [← modularJ_eq_iff, C.equation x hx, D.equation y hy, eq_comm]

theorem Chart.overlap (C D : Chart) {t : ℂ} (hc : t ∈ C.domain) (hd : t ∈ D.domain) :
    ∃ g : 𝒮ℒ, g • C.lift t = D.lift t := (C.same_orbit_iff D hc hd).mpr rfl

/-- Countability of the particular group acting on all the charts. -/
theorem countable_group : Countable 𝒮ℒ := by
  let M : SL(2, ℤ) → Fin 2 → Fin 2 → ℤ := fun g i j ↦ g i j
  have hm : Function.Injective M := by
    intro g h e
    exact Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun e i) j)
  let _ : Countable SL(2, ℤ) := hm.countable
  exact (countable_range (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)).to_subtype

private theorem det_one (g : 𝒮ℒ) : g.val.val.det = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Subgroup.HasDetOne.det_eq g.property]
  rfl

private theorem Chart.analytic_smul (C : Chart) (g : 𝒮ℒ) :
    AnalyticOnNhd ℂ (fun t ↦ ((g • C.lift t : ℍ) : ℂ)) C.domain := by
  intro t ht
  have hp : 0 < g.val.val.det := by rw [det_one]; exact one_pos
  have h := (UpperHalfPlane.analyticAt_smul hp (C.lift t)).comp_of_eq (C.analytic t ht) rfl
  simpa only [Function.comp_def, ofComplex_apply] using! h

/-- On each connected open overlap there is a *single* change of marking.
The argument uses countability, Baire's theorem and the analytic identity principle. -/
theorem Chart.transition (C D : Chart) {U : Set ℂ} (ho : IsOpen U) (hu : IsConnected U)
    (hU : U ⊆ C.domain ∩ D.domain) : ∃ g : 𝒮ℒ, ∀ t ∈ U, g • C.lift t = D.lift t := by
  let _ : Countable 𝒮ℒ := countable_group
  let _ : Nonempty U := hu.nonempty.to_subtype
  let _ : BaireSpace U := ho.baireSpace
  let S (g : 𝒮ℒ) := {x : U | ((g • C.lift x : ℍ) : ℂ) = D.lift x}
  have ha (g : 𝒮ℒ) := (C.analytic_smul g).mono (hU.trans inter_subset_left)
  have hb := D.analytic.mono (hU.trans inter_subset_right)
  have hs (g : 𝒮ℒ) : IsClosed (S g) :=
    isClosed_eq (ha g).continuousOn.domRestrict hb.continuousOn.domRestrict
  have hcov : (⋃ g, S g) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨g, hg⟩ := C.overlap D (hU x.property).1 (hU x.property).2
    exact mem_iUnion.mpr ⟨g, congrArg UpperHalfPlane.coe hg⟩
  obtain ⟨g, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hs hcov
  have he : (fun t ↦ ((g • C.lift t : ℍ) : ℂ)) =ᶠ[𝓝 (x : ℂ)] fun t ↦ (D.lift t : ℂ) := by
    filter_upwards [(ho.isOpenMap_subtype_val _ isOpen_interior).mem_nhds
      (mem_image_of_mem Subtype.val hx)] with t ht
    obtain ⟨y, hy, rfl⟩ := ht
    exact (show y ∈ S g from interior_subset hy)
  exact ⟨g, fun _ ht ↦ UpperHalfPlane.ext ((ha g).eqOn_of_preconnected_of_eventuallyEq hb
    hu.isPreconnected x.property he ht)⟩

/-- A fixed modular transformation relates the two germs at any point of overlap. -/
theorem Chart.transition_germ (C D : Chart) {t : ℂ} (hc : t ∈ C.domain) (hd : t ∈ D.domain) :
    ∃ g : 𝒮ℒ, ∀ᶠ x in 𝓝 t, g • C.lift x = D.lift x := by
  obtain ⟨U, ⟨ho, ht, hu⟩, hU⟩ := (LocallyConnectedSpace.open_connected_basis t).mem_iff.mp
    ((C.isOpen_domain.inter D.isOpen_domain).mem_nhds ⟨hc, hd⟩)
  obtain ⟨g, hg⟩ := C.transition D ho hu hU
  exact ⟨g, (ho.eventually_mem ht).mono hg⟩

end Q478.Twelve.LegendrePeriod

end
