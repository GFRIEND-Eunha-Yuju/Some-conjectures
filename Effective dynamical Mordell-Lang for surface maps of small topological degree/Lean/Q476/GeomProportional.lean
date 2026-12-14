import Mathlib

/-!
# Q476, §2. Identifying the projective point of a polynomial certificate

At the point being tested, `F` is the tuple of polynomial values and `y` is
the tuple of homogeneous coordinates in the factor with negative weight.
The exponent in the application is `n = m * (e + 1)`. The hypotheses `hF`
and `hy` allow individual coordinates in either tuple to vanish.
-/

namespace Q476.GeomProportional

variable {K ι : Type*} [Field K] {F y : ι → K}

/-- A single nonzero coordinate of the second tuple determines the scalar. -/
theorem exists_smul_of_cross (hF : F ≠ 0) (hy : y ≠ 0)
    (hcross : ∀ i j, F i * y j = F j * y i) :
    ∃ c : K, c ≠ 0 ∧ F = c • y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  have heq : F = (F j / y j) • y := by
    funext i
    change F i = F j / y j * y i
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hj).2 (hcross i j)
  refine ⟨F j / y j, ?_, heq⟩
  intro hzero
  apply hF
  rw [heq, hzero, zero_smul]

/-- The pure powers form a valid tuple of homogeneous coordinates. -/
theorem tuple_pow_ne_zero (n : ℕ) (hy : y ≠ 0) : y ^ n ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  refine Function.ne_iff.mpr ⟨j, ?_⟩
  rw [Pi.pow_apply]
  exact pow_ne_zero n hj

/-- Specialization to the minors checked by the certificate search. -/
theorem exists_smul_pow_of_cross (n : ℕ) (hF : F ≠ 0) (hy : y ≠ 0)
    (hcross : ∀ i j, F i * y j ^ n = F j * y i ^ n) :
    ∃ c : K, c ≠ 0 ∧ F = c • (y ^ n) := by
  apply exists_smul_of_cross hF (tuple_pow_ne_zero n hy)
  intro i j
  simpa only [Pi.pow_apply] using hcross i j

/-- The point defined by the certificate is exactly the point of pure powers. -/
theorem mk_eq_mk_pow_of_cross (n : ℕ) (hF : F ≠ 0) (hy : y ≠ 0)
    (hcross : ∀ i j, F i * y j ^ n = F j * y i ^ n) :
    Projectivization.mk K F hF =
      Projectivization.mk K (y ^ n) (tuple_pow_ne_zero n hy) := by
  obtain ⟨c, _, heq⟩ := exists_smul_pow_of_cross n hF hy hcross
  exact (Projectivization.mk_eq_mk_iff' K F (y ^ n) hF
    (tuple_pow_ne_zero n hy)).2 ⟨c, heq.symm⟩

/-- Abstract version. Both height laws are used only on nonzero tuples. -/
theorem height_eq_of_cross (h : (ι → K) → ℝ)
    (hscale : ∀ (z : ι → K), z ≠ 0 → ∀ c : K, c ≠ 0 → h (c • z) = h z)
    (hpow : ∀ (z : ι → K), z ≠ 0 → ∀ n : ℕ, h (z ^ n) = (n : ℝ) * h z)
    (n : ℕ) (hF : F ≠ 0) (hy : y ≠ 0)
    (hcross : ∀ i j, F i * y j ^ n = F j * y i ^ n) :
    h F = (n : ℝ) * h y := by
  obtain ⟨c, hc, heq⟩ := exists_smul_pow_of_cross n hF hy hcross
  rw [heq, hscale _ (tuple_pow_ne_zero n hy) c hc, hpow y hy n]

/-- The two laws in the abstract statement hold for Mathlib's relative height. -/
theorem logHeight_eq_of_cross [Finite ι] [Height.AdmissibleAbsValues K]
    (n : ℕ) (hF : F ≠ 0) (hy : y ≠ 0)
    (hcross : ∀ i j, F i * y j ^ n = F j * y i ^ n) :
    Height.logHeight F = (n : ℝ) * Height.logHeight y :=
  height_eq_of_cross Height.logHeight
    (fun z _ _ hc => Height.logHeight_smul_eq_logHeight z hc)
    (fun z _ k => Height.logHeight_pow z k) n hF hy hcross

/-- Normalize the logarithmic heights of the two projective points by the
degree of the fixed number field containing their coordinates. -/
theorem normalized_logHeight_eq_of_cross [Finite ι] [NumberField K]
    (n : ℕ) (hF : F ≠ 0) (hy : y ≠ 0)
    (hcross : ∀ i j, F i * y j ^ n = F j * y i ^ n) :
    Projectivization.logHeight (Projectivization.mk K F hF) / (Module.finrank ℚ K : ℝ) =
      (n : ℝ) * (Projectivization.logHeight (Projectivization.mk K y hy) /
        (Module.finrank ℚ K : ℝ)) := by
  rw [Projectivization.logHeight_mk hF, Projectivization.logHeight_mk hy,
    logHeight_eq_of_cross n hF hy hcross, mul_div_assoc]

end Q476.GeomProportional
