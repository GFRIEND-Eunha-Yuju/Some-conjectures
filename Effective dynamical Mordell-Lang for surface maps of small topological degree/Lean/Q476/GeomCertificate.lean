import Mathlib
import Q476.GeomProportional
import Q476.GeomLocal
import Q476.GeomPlaces

/-!
# Q476, §2. A polynomial certificate gives an explicit height bound

The coefficient and multidegree tests refer to the original polynomial
support. At each point choose any member of the family whose evaluation
is nonzero. The coefficient bound can be fixed before choosing the point.
-/

namespace Q476.GeomCertificate

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem integral_le_one (v : FinitePlace K) {a : K} (ha : IsIntegral ℤ a) :
    v a ≤ 1 := by
  rw [← mem_integralClosure_iff ℤ K] at ha
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal (⟨a, ha⟩ : 𝓞 K)

variable {I J : Type*} {D : I → Type*}
  [Fintype I] [∀ i, Fintype (D i)] [Fintype J]

/-- A common integer bound works for a finite family of polynomial
vectors, independently of their evaluation points. -/
theorem exists_coefficient_bound {T : Type*} [Finite T]
    (p : T → J → MvPolynomial (Sigma D ⊕ J) K) :
    ∃ A : ℕ, 1 ≤ (A : ℝ) ∧ ∀ t (v : InfinitePlace K) j,
      (∑ d ∈ (p t j).support, v ((p t j).coeff d)) ≤ (A : ℝ) := by
  let value : T × InfinitePlace K × J → ℝ := fun z =>
    ∑ d ∈ (p z.1 z.2.2).support, z.2.1 ((p z.1 z.2.2).coeff d)
  obtain ⟨B, hB⟩ := (Set.finite_range value).bddAbove
  obtain ⟨A, hA⟩ := exists_nat_gt (max 1 B)
  refine ⟨A, (le_max_left _ _).trans hA.le, fun t v j => ?_⟩
  have h : value (t, v, j) ≤ B := hB (Set.mem_range_self (t, v, j))
  exact h.trans ((le_max_right _ _).trans hA.le)

/-- The pointwise certificate, with no local or global height hypotheses. -/
theorem height_comparison
    (x : ∀ i, D i → K) (y F : J → K)
    (p : J → MvPolynomial (Sigma D ⊕ J) K)
    {m e : ℕ} (hm : 0 < m) (c : I → ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) (hF : F ≠ 0)
    (heval : ∀ j, F j = MvPolynomial.eval (GeomLocal.coordinates x y) (p j))
    (hd : ∀ j, GeomLocal.HasDegrees (p j) m c)
    (hintegral : ∀ j, ∀ d ∈ (p j).support, IsIntegral ℤ ((p j).coeff d))
    (hcoeff : ∀ (v : InfinitePlace K) j, (∑ d ∈ (p j).support, v ((p j).coeff d)) ≤ A)
    (hcross : ∀ i j, F i * y j ^ (m * (e + 1)) = F j * y i ^ (m * (e + 1))) :
    (e : ℝ) * GeomPlaces.normalizedHeight y ≤
      (∑ i, (c i : ℝ) * GeomPlaces.normalizedHeight (x i)) + Real.log A / m := by
  refine GeomPlaces.height_comparison x y F c hm A hx hy hF
    (GeomProportional.logHeight_eq_of_cross (m * (e + 1)) hF hy hcross) ?_ ?_
  · intro v
    exact GeomLocal.log_bound v.val x y F p m c hx hy hF heval hd
      (zero_lt_one.trans_le hA) (fun j => Or.inl (hcoeff v j))
  · intro v
    exact GeomLocal.log_bound_nonarch v.val (fun a b => FinitePlace.add_le v a b)
      x y F p m c hx hy hF heval hd (fun j d h => integral_le_one v (hintegral j d h))

theorem normalizedHeight_eq_finrank {ι : Type*} [Finite ι] (x : ι → K) :
    GeomPlaces.normalizedHeight x =
      Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [GeomPlaces.normalizedHeight, NumberField.totalWeight_eq_finrank]


/-- Clear the denominators of all the coefficients with a single nonzero
scalar, even if some polynomial vectors vanish identically. -/
theorem clear_denominators {T : Type*} [Finite T]
    (p : T → J → MvPolynomial (Sigma D ⊕ J) K) :
    ∃ b : K, b ≠ 0 ∧ ∀ t j, ∀ d ∈ (p t j).support, IsIntegral ℤ (b * (p t j).coeff d) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K))
    (fun z : Σ t, Σ j, ↥((p t j).support) => (p z.1 z.2.1).coeff z.2.2.val)
  refine ⟨algebraMap (𝓞 K) K b.val, (IsLocalization.map_units K b).ne_zero, ?_⟩
  intro t j d hd
  obtain ⟨a, ha⟩ := hb ⟨t, j, d, hd⟩
  change algebraMap (𝓞 K) K a = b.val • (p t j).coeff d at ha
  rw [Algebra.smul_def] at ha
  rw [← ha]
  exact a.isIntegral_coe

/-- For a finite family over a number field a single integer A works for
all points and every choice of a nonvanishing member at each point. -/
theorem uniform_height_comparison {T : Type*} [Finite T]
    (p : T → J → MvPolynomial (Sigma D ⊕ J) K)
    {m : ℕ} (hm : 0 < m) (e : ℕ) (c : I → ℕ)
    (hd : ∀ t j, GeomLocal.HasDegrees (p t j) m c) :
    ∃ A : ℕ, 1 ≤ (A : ℝ) ∧ ∀ (t : T) (x : ∀ i, D i → K) (y F : J → K),
      (∀ i, x i ≠ 0) → y ≠ 0 → F ≠ 0 →
      (∀ j, F j = MvPolynomial.eval (GeomLocal.coordinates x y) (p t j)) →
      (∀ i j, F i * y j ^ (m * (e + 1)) = F j * y i ^ (m * (e + 1))) →
      (e : ℝ) * GeomPlaces.normalizedHeight y ≤
        (∑ i, (c i : ℝ) * GeomPlaces.normalizedHeight (x i)) + Real.log A / m := by
  obtain ⟨b, hb, hint⟩ := clear_denominators p
  let q := fun t j => MvPolynomial.C b * p t j
  have hs (t : T) (j : J) : (q t j).support ⊆ (p t j).support := by
    intro d h
    rw [MvPolynomial.mem_support_iff] at h ⊢
    rw [show q t j = MvPolynomial.C b * p t j from rfl, MvPolynomial.coeff_C_mul] at h
    exact right_ne_zero_of_mul h
  obtain ⟨A, hA, hcoeff⟩ := exists_coefficient_bound q
  refine ⟨A, hA, ?_⟩
  intro t x y F hx hy hF heval hcross
  refine height_comparison x y (fun j => b * F j) (q t) (e := e) hm c hA hx hy
    ?_ ?_ ?_ ?_ (hcoeff t) ?_
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hF
    exact Function.ne_iff.mpr ⟨j, mul_ne_zero hb hj⟩
  · intro j
    simp only [q, map_mul, MvPolynomial.eval_C, heval j]
  · exact fun j d h => hd t j d (hs t j h)
  · intro j d h
    rw [show q t j = MvPolynomial.C b * p t j from rfl, MvPolynomial.coeff_C_mul]
    exact hint t j d (hs t j h)
  · intro i j
    rw [mul_assoc, mul_assoc, hcross i j]

end Q476.GeomCertificate
