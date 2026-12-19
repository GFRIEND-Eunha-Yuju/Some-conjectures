import Q478.BranchLegendre
import Q478.DyadicIntegral

/-!
# The Legendre family and its complex j-fibers in Example 5.2

We bound the fibers using the six transformations in `Branch.legendreJ_orbit`.
The Weierstrass model is defined over any commutative ring, including the actual
coordinate ring of the dyadic chart. Its complex elliptic locus and j-invariant
recover the domain and the rational function used in the fiber bound.
-/

namespace Q478.Twelve

noncomputable section

/-- Parameters on the punctured complex line with given Legendre invariant. -/
def legendreFiber (c : ℂ) : Set ℂ :=
  {t | t ≠ 0 ∧ t ≠ 1 ∧ Branch.legendreJ t = c}

theorem legendreFiber_finite (c : ℂ) : (legendreFiber c).Finite :=
  Branch.legendreJ_finite c

/-- The six transformed parameters need not be distinct. -/
theorem legendreFiber_ncard_le (c : ℂ) : (legendreFiber c).ncard ≤ 6 := by
  rcases (legendreFiber c).eq_empty_or_nonempty with h | ⟨t, ht, ht', htc⟩
  · simp [h]
  · have hs : legendreFiber c ⊆
        ({t, 1 - t, 1 / t, 1 / (1 - t), t / (t - 1), (t - 1) / t} : Set ℂ) := by
      rintro x ⟨hx, hx', hxc⟩
      exact Branch.legendreJ_orbit ht ht' hx hx' (hxc.trans htc.symm)
    refine (Set.ncard_le_ncard hs (by simp)).trans ?_
    iterate 5 grw [Set.ncard_insert_le]
    simp

/-- The complex fiber bound with the formula of Example 5.2 written out. -/
theorem legendreJ_complex_fibers (c : ℂ) :
    {t : ℂ | t ≠ 0 ∧ t ≠ 1 ∧ 256 * (1 - t + t ^ 2) ^ 3 / (t ^ 2 * (1 - t) ^ 2) = c}.Finite ∧
    {t : ℂ | t ≠ 0 ∧ t ≠ 1 ∧ 256 * (1 - t + t ^ 2) ^ 3 / (t ^ 2 * (1 - t) ^ 2) = c}.ncard ≤ 6 :=
  ⟨legendreFiber_finite c, legendreFiber_ncard_le c⟩

section Model

variable {R : Type*} [CommRing R]

/-- Weierstrass coefficients of the Legendre family. -/
def legendreCurve (t : R) : WeierstrassCurve R :=
  ⟨0, -(1 + t), 0, t, 0⟩

theorem legendreCurve_map {S : Type*} [CommRing S] (f : R →+* S) (t : R) :
    (legendreCurve t).map f = legendreCurve (f t) := by
  simp [legendreCurve, WeierstrassCurve.map]

theorem legendreCurve_equation (t x y : R) :
    (legendreCurve t).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - t) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [legendreCurve, WeierstrassCurve.toAffine, zero_mul, add_zero]
  ring_nf

theorem legendreCurve_c₄ (t : R) : (legendreCurve t).c₄ = 16 * (1 - t + t ^ 2) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, legendreCurve]
  ring

theorem legendreCurve_Δ (t : R) : (legendreCurve t).Δ = 16 * t ^ 2 * (1 - t) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, legendreCurve]
  ring

/-- With 2 invertible, the discriminant cuts out precisely the given principal open. -/
theorem legendreCurve_isElliptic_iff_of_two_isUnit (t : R) (h₂ : IsUnit (2 : R)) :
    (legendreCurve t).IsElliptic ↔ IsUnit (t * (t - 1)) := by
  rw [WeierstrassCurve.isElliptic_iff, legendreCurve_Δ,
    show 16 * t ^ 2 * (1 - t) ^ 2 = 2 ^ 4 * (t * (t - 1)) ^ 2 by ring,
    IsUnit.mul_iff, isUnit_pow_iff two_ne_zero, and_iff_right (h₂.pow 4)]

end Model

/-- The family is elliptic over `ℤ[1/2][X, 1/(X(X-1))]` itself. -/
theorem legendreCurve_chart_isElliptic : (legendreCurve legendreCoord).IsElliptic := by
  have h₂ : IsUnit (2 : LegendreRing) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using
      dyadic_two_isUnit.map (algebraMap DyadicInt LegendreRing)
  rw [legendreCurve_isElliptic_iff_of_two_isUnit _ h₂]
  simpa only [legendreDen, legendreCoord, map_mul, map_sub, map_one] using
    IsLocalization.Away.algebraMap_isUnit (S := LegendreRing) legendreDen

theorem legendreCurve_isElliptic_iff (t : ℂ) :
    (legendreCurve t).IsElliptic ↔ t ≠ 0 ∧ t ≠ 1 := by
  rw [legendreCurve_isElliptic_iff_of_two_isUnit t (isUnit_iff_ne_zero.mpr two_ne_zero),
    isUnit_iff_ne_zero, mul_ne_zero_iff, sub_ne_zero]

/-- Mathlib's j-invariant agrees with the rational function on the entire elliptic locus. -/
theorem legendreCurve_j (t : ℂ) [(legendreCurve t).IsElliptic] :
    (legendreCurve t).j = Branch.legendreJ t := by
  obtain ⟨ht, ht'⟩ := (legendreCurve_isElliptic_iff t).mp inferInstance
  have h := sub_ne_zero.mpr ht'.symm
  rw [WeierstrassCurve.j_eq, legendreCurve_Δ, legendreCurve_c₄, Branch.legendreJ]
  field_simp
  ring

/-- A geometric fiber, defined using the ellipticity witness required by Mathlib's `j`. -/
def legendreCurveFiber (c : ℂ) : Set ℂ :=
  {t | ∃ h : (legendreCurve t).IsElliptic, letI := h; (legendreCurve t).j = c}

theorem legendreCurveFiber_eq (c : ℂ) : legendreCurveFiber c = legendreFiber c := by
  ext t
  constructor
  · rintro ⟨h, hj⟩
    obtain ⟨ht, ht'⟩ := (legendreCurve_isElliptic_iff t).mp h
    exact ⟨ht, ht', (legendreCurve_j t).symm.trans hj⟩
  · rintro ⟨ht, ht', hj⟩
    have h := (legendreCurve_isElliptic_iff t).mpr ⟨ht, ht'⟩
    exact ⟨h, (legendreCurve_j t).trans hj⟩

theorem legendreCurve_fibers (c : ℂ) :
    (legendreCurveFiber c).Finite ∧ (legendreCurveFiber c).ncard ≤ 6 := by
  rw [legendreCurveFiber_eq]
  exact ⟨legendreFiber_finite c, legendreFiber_ncard_le c⟩

/-- At j = 1728 the six transformations give just three different parameters. -/
theorem legendreFiber_1728 : legendreFiber 1728 = {-1, 1 / 2, 2} := by
  ext t
  constructor
  · rintro ⟨ht, ht', hj⟩
    have h₂ : Branch.legendreJ (2 : ℂ) = 1728 := by norm_num [Branch.legendreJ]
    have h := Branch.legendreJ_orbit (by norm_num) (by norm_num) ht ht' (hj.trans h₂.symm)
    norm_num at h ⊢
    tauto
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl) <;> norm_num [legendreFiber, Branch.legendreJ]

/-- The full complex j = 1728 fiber is the image of the integral chart points. -/
theorem legendreCurveFiber_1728_eq_integral :
    legendreCurveFiber 1728 = (fun t : ℚ ↦ (t : ℂ)) '' {t | IntegralParameter t} := by
  have hs : {t | IntegralParameter t} = ({-1, 1 / 2, 2} : Set ℚ) := by
    ext t
    simp [integral_parameters]
  rw [legendreCurveFiber_eq, legendreFiber_1728, hs]
  simp

theorem legendreCurveFiber_1728_ncard : (legendreCurveFiber 1728).ncard = 3 := by
  rw [legendreCurveFiber_eq, legendreFiber_1728, Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]

/-! ## Specialization to complex points of the integral chart -/

/-- The j-invariant as an element of the coordinate ring. -/
def legendreChartJ : LegendreRing :=
  letI := legendreCurve_chart_isElliptic
  (legendreCurve legendreCoord).j

theorem legendreChartJ_specialize (f : LegendreRing →+* ℂ) :
    f legendreCoord ∈ legendreCurveFiber (f legendreChartJ) := by
  have := legendreCurve_chart_isElliptic
  rw [legendreCurveFiber, Set.mem_ofPred_eq, ← legendreCurve_map]
  exact ⟨inferInstance, WeierstrassCurve.map_j _ f⟩

/-- Evaluation at the coordinate identifies the two fibers, including the empty case. -/
theorem legendreChartJ_bijOn (c : ℂ) :
    Set.BijOn (fun f : LegendreRing →+* ℂ ↦ f legendreCoord)
      {f | f legendreChartJ = c} (legendreFiber c) := by
  have spec (f : LegendreRing →+* ℂ) : f legendreCoord ∈ legendreFiber (f legendreChartJ) := by
    rw [← legendreCurveFiber_eq]
    exact legendreChartJ_specialize f
  refine ⟨?_, ?_, ?_⟩
  · rintro f (hf : f legendreChartJ = c)
    rw [← hf]
    exact spec f
  · intro f _ g _ h
    apply IsLocalization.ringHom_ext (Submonoid.powers legendreDen)
    refine Polynomial.ringHom_ext' ?_ h
    apply IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ))
    exact Subsingleton.elim _ _
  · rintro t ⟨ht, ht', hj⟩
    let i : DyadicInt →+* ℂ := (Rat.castHom ℂ).comp dyadicRing.val.toRingHom
    let e := Polynomial.eval₂RingHom i t
    have he : e Polynomial.X = t := Polynomial.eval₂_X _ _
    have hu : IsUnit (e legendreDen) := by
      rw [legendreDen, map_mul, map_sub, map_one, he, isUnit_iff_ne_zero]
      exact mul_ne_zero ht (sub_ne_zero.mpr ht')
    let f : LegendreRing →+* ℂ := IsLocalization.Away.lift legendreDen hu
    have hf : f legendreCoord = t := by
      unfold f legendreCoord
      rw [IsLocalization.Away.lift_eq, he]
    refine ⟨f, ?_, hf⟩
    exact (spec f).2.2.symm.trans (by rw [hf, hj])

/-- The same bound for actual complex points, viewed as ring maps out of the chart. -/
theorem legendreChartJ_fibers (c : ℂ) :
    {f : LegendreRing →+* ℂ | f legendreChartJ = c}.Finite ∧
    {f : LegendreRing →+* ℂ | f legendreChartJ = c}.ncard ≤ 6 := by
  have h := legendreChartJ_bijOn c
  exact ⟨h.finite_iff_finite.mpr (legendreFiber_finite c),
    h.ncard_eq.le.trans (legendreFiber_ncard_le c)⟩

end

end Q478.Twelve
