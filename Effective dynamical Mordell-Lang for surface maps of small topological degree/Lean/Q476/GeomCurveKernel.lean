import Mathlib
import Q476.GeomSharpCertificate
import Q476.GeomCertificate
import Q476.GeomKernelHilbert
import Q476.GrowthArithmetic

/-!
# Q476, §§4 and 7. One polynomial certificate per integral curve

The two restrictions have bidegrees (mB,m) and (mB,m(e+2)).
Removing the pivot leaves exactly one fewer constraint than the number of
coordinates. A finite exceptional locus can be absorbed into the height bound.
-/

namespace Q476.GeomCurveKernel

open GeomPlaces

/-- The number J here counts constraints. The strict integer slope gap
absorbs both constant terms, regardless of their signs. -/
theorem eventually_curve_gap (V W : ℕ → ℕ) (J B e D₀ D₁ : ℕ)
    (gap : J * (e + 1) * D₁ < B * D₀ + D₁) (c d : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (V m : ℝ) = ((B : ℝ) * D₀ + D₁) * m + c ∧
      (W m : ℝ) = ((B : ℝ) * D₀ + ((e : ℝ) + 2) * D₁) * m + d) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → J * (W m - V m) < V m := by
  obtain ⟨N, hN⟩ := hilbert
  obtain ⟨M, hM⟩ := exists_nat_gt ((J : ℝ) * d - (J + 1 : ℝ) * c)
  have margin : (J : ℝ) * ((e : ℝ) + 1) * D₁ + 1 ≤ (B : ℝ) * D₀ + D₁ := by
    exact_mod_cast (show J * (e + 1) * D₁ + 1 ≤ B * D₀ + D₁ from gap)
  refine ⟨max N M, ?_⟩
  intro m hm
  obtain ⟨hstart, hlarge⟩ := max_le_iff.mp hm
  obtain ⟨hv, hw⟩ := hN m hstart
  have large := hM.trans_le (Nat.cast_le.mpr hlarge)
  have cross : (J : ℝ) * W m < ((J : ℝ) + 1) * V m := by
    rw [hv, hw]
    linarith only [large, mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α := ℝ) m)]
  apply GeomKernelHilbert.kernel_gap_of_cross
  exact_mod_cast cross

/-- The conservative slope uses all J coordinates, including the pivot. -/
theorem sufficient_pair_gap (J b L Δ D₀ D₁ : ℕ) (first : 1 ≤ D₀)
    (second : D₁ ≤ b ^ L * Δ) :
    J * (1 + 1) * D₁ < (2 * J * b ^ L * Δ + 1) * D₀ + D₁ := by
  calc
    _ ≤ J * (1 + 1) * (b ^ L * Δ) := Nat.mul_le_mul_left _ second
    _ = 2 * J * b ^ L * Δ := by ring
    _ < 2 * J * b ^ L * Δ + 1 := Nat.lt_succ_self _
    _ ≤ (2 * J * b ^ L * Δ + 1) * D₀ := Nat.le_mul_of_pos_right _ first
    _ ≤ _ := Nat.le_add_right _ _

theorem pair_gap_after_pivot (J b L Δ D₀ D₁ : ℕ) (first : 1 ≤ D₀)
    (second : D₁ ≤ b ^ L * Δ) :
    (J - 1) * (1 + 1) * D₁ < (2 * J * b ^ L * Δ + 1) * D₀ + D₁ :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le J 1)))
    (sufficient_pair_gap J b L Δ D₀ D₁ first second)

/-- The new upper bound remains strictly below the growth factor. -/
theorem pair_growth_gap {b L : ℕ} (J Δ : ℕ) (hb : 1 ≤ b)
    (length : 2 * J * Δ + 1 < 2 ^ L) :
    2 * J * b ^ L * Δ + 1 < (2 * b) ^ L := by
  calc
    _ = b ^ L * (2 * J * Δ) + 1 := by ring
    _ < _ := Growth.growth_gap_of_degree hb length

/-- With both points projected to the line there is only one constraint.
This includes degree two and gives the factor 3/2 in the height estimate. -/
theorem doubling_gap {J D₀ D₁ : ℕ} (card : J = 2) (positive : 0 < D₁)
    (degree : 2 * D₁ ≤ D₀) :
    (J - 1) * (3 + 1) * D₁ < 2 * D₀ + D₁ := by
  subst J
  omega

variable {K X Z J : Type*} [Field K] [Fintype J]

noncomputable def pairDimension (x : X → Fin 1 → J → K) (y : X → J → K)
    (B m r : ℕ) : ℕ :=
  Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => J) x y
    (fun i => m * ![B] i) r)

noncomputable def vector (p : J → MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K)
    (x : Fin 1 → J → K) (y : J → K) (j : J) : K :=
  MvPolynomial.eval (GeomLocal.coordinates (D := fun _ : Fin 1 => J) x y) (p j)

/-- Polynomial existence is stated over an arbitrary field, so it can be
applied on geometric points even if rational points are not dense. -/
theorem exists_pair_certificate [TopologicalSpace Z]
    (ι : X → Z) (x : Z → Fin 1 → J → K) (y : Z → J → K)
    (j₀ : J) (pivot : ∀ u, y (ι u) j₀ ≠ 0)
    (B e D₀ D₁ : ℕ) (gap : (Fintype.card J - 1) * (e + 1) * D₁ < B * D₀ + D₁)
    (c d : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (pairDimension (x ∘ ι) (y ∘ ι) B m m : ℝ) = ((B : ℝ) * D₀ + D₁) * m + c ∧
      (pairDimension (x ∘ ι) (y ∘ ι) B m (m + m * (e + 1)) : ℝ) =
        ((B : ℝ) * D₀ + ((e : ℝ) + 2) * D₁) * m + d)
    (closed : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
      GeomGraded.HasDegrees (D := fun _ : Fin 1 => J) r
        (fun i => m * ![B] i) (m + m * (e + 1)) →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 1 => J) (x z) (y z)) r = 0}) :
    ∃ (m : ℕ) (p : J → MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K),
      0 < m ∧
      (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => J) (p j) m ![B]) ∧
      (∃ u, vector p (x (ι u)) (y (ι u)) j₀ ≠ 0) ∧
      ∀ z ∈ closure (Set.range ι), ∀ i j,
        vector p (x z) (y z) i * y z j ^ (m * (e + 1)) =
        vector p (x z) (y z) j * y z i ^ (m * (e + 1)) := by
  obtain ⟨N, bound⟩ := eventually_curve_gap
    (fun m => pairDimension (x ∘ ι) (y ∘ ι) B m m)
    (fun m => pairDimension (x ∘ ι) (y ∘ ι) B m (m + m * (e + 1)))
    (Fintype.card J - 1) B e D₀ D₁ gap c d hilbert
  let m := N + 1
  obtain ⟨p, hp, hn, hc⟩ := GeomSharpCertificate.exists_certificate_on_closure
    (D := fun _ : Fin 1 => J) ι x y ![B] m (m * (e + 1)) j₀ pivot
    (bound m (Nat.le_succ N)) (closed m)
  exact ⟨m, p, Nat.succ_pos N, hp, hn, hc⟩

/-- A single finite exceptional set changes only the additive constant. -/
theorem absorb_finite {S : Type*} (f g : S → ℝ) (domain bad : Set S)
    (finite : bad.Finite) (C : ℝ)
    (off : ∀ z ∈ domain, z ∉ bad → f z ≤ g z + C) :
    ∃ A : ℕ, 1 ≤ (A : ℝ) ∧ ∀ z ∈ domain, f z ≤ g z + Real.log A := by
  obtain ⟨M, hM⟩ := (finite.image (fun z => f z - g z)).bddAbove
  obtain ⟨A, hA⟩ := exists_nat_gt (max 1 (Real.exp (max M C)))
  have large : max M C ≤ Real.log A := by
    calc
      _ = Real.log (Real.exp (max M C)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hA.le)
  refine ⟨A, (le_max_left _ _).trans hA.le, ?_⟩
  intro z hz
  by_cases h : z ∈ bad
  · have err : f z - g z ≤ M := hM ⟨z, h, rfl⟩
    linarith only [err, (le_max_left M C).trans large]
  · exact (off z hz h).trans (add_le_add le_rfl ((le_max_right M C).trans large))

variable [NumberField K]

theorem uniform_pair (p : J → MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K)
    {m B : ℕ} (hm : 0 < m) (e : ℕ)
    (hp : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => J) (p j) m ![B]) :
    ∃ A : ℕ, 1 ≤ (A : ℝ) ∧ ∀ (x : Fin 1 → J → K) (y : J → K),
      (∀ i, x i ≠ 0) → y ≠ 0 → vector p x y ≠ 0 →
      (∀ i j, vector p x y i * y j ^ (m * (e + 1)) =
        vector p x y j * y i ^ (m * (e + 1))) →
      (e : ℝ) * normalizedHeight y ≤ B * normalizedHeight (x 0) + Real.log A / m := by
  obtain ⟨A, hA, h⟩ := GeomCertificate.uniform_height_comparison
    (D := fun _ : Fin 1 => J) (fun _ : Unit => p) hm e ![B] (fun _ => hp)
  refine ⟨A, hA, ?_⟩
  intro x y hx hy hn hc
  simpa [Fin.sum_univ_one] using h () x y (vector p x y) hx hy hn (fun _ => rfl) hc

/-- The proper-zero-set hypothesis applies to one coordinate of the
certificate. Thus it suffices to bound the heights of finitely many points. -/
theorem exists_height_certificate [TopologicalSpace Z]
    (ι : X → Z) (x : Z → Fin 1 → J → K) (y : Z → J → K)
    (j₀ : J) (pivot : ∀ u, y (ι u) j₀ ≠ 0)
    (hx : ∀ z ∈ closure (Set.range ι), ∀ i, x z i ≠ 0)
    (hy : ∀ z ∈ closure (Set.range ι), y z ≠ 0)
    (B e D₀ D₁ : ℕ) (gap : (Fintype.card J - 1) * (e + 1) * D₁ < B * D₀ + D₁)
    (c d : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (pairDimension (x ∘ ι) (y ∘ ι) B m m : ℝ) = ((B : ℝ) * D₀ + D₁) * m + c ∧
      (pairDimension (x ∘ ι) (y ∘ ι) B m (m + m * (e + 1)) : ℝ) =
        ((B : ℝ) * D₀ + ((e : ℝ) + 2) * D₁) * m + d)
    (closed : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
      GeomGraded.HasDegrees (D := fun _ : Fin 1 => J) r
        (fun i => m * ![B] i) (m + m * (e + 1)) →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 1 => J) (x z) (y z)) r = 0})
    (zeros : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
      GeomLocal.HasDegrees (D := fun _ : Fin 1 => J) r m ![B] →
      (∃ u, MvPolynomial.eval (GeomLocal.coordinates (D := fun _ : Fin 1 => J)
        (x (ι u)) (y (ι u))) r ≠ 0) →
      {z ∈ closure (Set.range ι) | MvPolynomial.eval
        (GeomLocal.coordinates (D := fun _ : Fin 1 => J) (x z) (y z)) r = 0}.Finite) :
    ∃ A : ℕ, 1 ≤ (A : ℝ) ∧ ∀ z ∈ closure (Set.range ι),
      (e : ℝ) * normalizedHeight (y z) ≤ B * normalizedHeight (x z 0) + Real.log A := by
  obtain ⟨m, p, hm, hp, hn, hc⟩ :=
    exists_pair_certificate ι x y j₀ pivot B e D₀ D₁ gap c d hilbert closed
  obtain ⟨A, _, bound⟩ := uniform_pair p (B := B) hm e hp
  refine absorb_finite (fun z => (e : ℝ) * normalizedHeight (y z))
    (fun z => B * normalizedHeight (x z 0)) _ _ (zeros m (p j₀) (hp j₀) hn)
    (Real.log A / m) ?_
  intro z hz off
  refine bound (x z) (y z) (hx z hz) (hy z hz) ?_ (hc z hz)
  intro hv
  exact off ⟨hz, congrFun hv j₀⟩

end Q476.GeomCurveKernel
