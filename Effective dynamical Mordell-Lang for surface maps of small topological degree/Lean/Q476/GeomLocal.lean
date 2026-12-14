import Mathlib

/-!
# Q476, §2. Local estimates for multihomogeneous certificates

Variables indexed by `Sum.inl ⟨i, a⟩` are in the positive blocks.
Variables indexed by `Sum.inr j` are in the distinguished block.
At an infinite place the constant bounds the sum of the coefficient
absolute values of each polynomial. At a finite place the ultrametric
inequality allows the constant 1 for integral coefficients.
-/

namespace Q476.GeomLocal

variable {K : Type*} [Field K]

/-- The two coefficient estimates needed for an arbitrary finite expansion.
The empty sum is allowed, including at a nonarchimedean place. -/
theorem sum_mul_le {T : Type*} (v : AbsoluteValue K ℝ) (s : Finset T)
    (coeff term : T → K) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hterm : ∀ t ∈ s, v (term t) ≤ B)
    (hcoeff : (∑ t ∈ s, v (coeff t)) ≤ A ∨
      (IsNonarchimedean v ∧ ∀ t ∈ s, v (coeff t) ≤ A)) :
    v (∑ t ∈ s, coeff t * term t) ≤ A * B := by
  rcases hcoeff with hsum | ⟨hv, hcoeff⟩
  · calc
      _ ≤ ∑ t ∈ s, v (coeff t * term t) := v.sum_le _ _
      _ ≤ ∑ t ∈ s, v (coeff t) * B := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [v.map_mul]
        exact mul_le_mul_of_nonneg_left (hterm t ht) (v.nonneg _)
      _ = (∑ t ∈ s, v (coeff t)) * B := (Finset.sum_mul ..).symm
      _ ≤ A * B := mul_le_mul_of_nonneg_right hsum hB
  · rcases s.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simpa only [Finset.sum_empty, map_zero] using mul_nonneg hA hB
    letI : Nonempty ↥s := ⟨⟨t, ht⟩⟩
    refine (hv.apply_sum_le (s := s) (l := fun i => coeff i * term i)).trans ?_
    refine ciSup_le fun i => ?_
    rw [v.map_mul]
    exact mul_le_mul (hcoeff _ i.prop) (hterm _ i.prop) (v.nonneg _) hA

/-- One block of variables contributes its local maximum raised to the
sum of exponents in that block. -/
theorem block_le {T : Type*} [Fintype T] (v : AbsoluteValue K ℝ)
    (z : T → K) (exponent : T → ℕ) :
    v (∏ j, z j ^ exponent j) ≤ (⨆ j, v (z j)) ^ (∑ j, exponent j) := by
  rw [v.map_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => ?_
  rw [v.map_pow]
  exact pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup (fun i => v (z i)) j) _

theorem max_pos {T : Type*} [Finite T] (v : AbsoluteValue K ℝ)
    {z : T → K} (hz : z ≠ 0) : 0 < ⨆ j, v (z j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  change z j ≠ 0 at hj
  exact (v.pos hj).trans_le (Finite.le_ciSup (fun i => v (z i)) j)

variable {I J : Type*} {D : I → Type*}
  [Fintype I] [∀ i, Fintype (D i)] [Fintype J]

/-- Coordinates for simultaneous evaluation in all blocks. -/
def coordinates (x : ∀ i, D i → K) (y : J → K) : (Sigma D ⊕ J) → K :=
  Sum.elim (fun a => x a.1 a.2) y

/-- The support test for multidegree `(m c₁, …, m cᵣ, m)`. -/
def HasDegrees (p : MvPolynomial (Sigma D ⊕ J) K) (m : ℕ) (c : I → ℕ) : Prop :=
  ∀ d ∈ p.support, (∀ i, (∑ a, d (Sum.inl ⟨i, a⟩)) = m * c i) ∧
    (∑ j, d (Sum.inr j)) = m

/-- A monomial estimate with the exact multidegree, even if some coordinate
maxima are strictly below one. -/
theorem monomial_le (v : AbsoluteValue K ℝ) (x : ∀ i, D i → K) (y : J → K)
    (d : (Sigma D ⊕ J) →₀ ℕ) (m : ℕ) (c : I → ℕ)
    (hd : ∀ i, (∑ a, d (Sum.inl ⟨i, a⟩)) = m * c i)
    (hy : (∑ j, d (Sum.inr j)) = m) :
    v (∏ t ∈ d.support, coordinates x y t ^ d t) ≤
      (∏ i, (⨆ a, v (x i a)) ^ (m * c i)) * (⨆ j, v (y j)) ^ m := by
  change v (d.prod (fun t k => coordinates x y t ^ k)) ≤ _
  rw [Finsupp.prod_pow, Fintype.prod_sum_type, Fintype.prod_sigma, v.map_mul, v.map_prod]
  refine mul_le_mul ?_ ?_ (v.nonneg _) (Finset.prod_nonneg fun i _ =>
    pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v (x i)) _)
  · refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => ?_
    rw [← hd i]
    exact block_le v (x i) (fun a => d (Sum.inl ⟨i, a⟩))
  · rw [← hy]
    exact block_le v y (fun j => d (Sum.inr j))

/-- The bound for one polynomial, using its actual support and coefficients. -/
theorem eval_le (v : AbsoluteValue K ℝ) (x : ∀ i, D i → K) (y : J → K)
    (p : MvPolynomial (Sigma D ⊕ J) K) (m : ℕ) (c : I → ℕ)
    (hd : HasDegrees p m c) {A : ℝ} (hA : 0 ≤ A)
    (hcoeff : (∑ d ∈ p.support, v (p.coeff d)) ≤ A ∨
      (IsNonarchimedean v ∧ ∀ d ∈ p.support, v (p.coeff d) ≤ A)) :
    v (MvPolynomial.eval (coordinates x y) p) ≤
      A * ((∏ i, (⨆ a, v (x i a)) ^ (m * c i)) * (⨆ j, v (y j)) ^ m) := by
  rw [MvPolynomial.eval_eq]
  refine sum_mul_le v p.support p.coeff
    (fun d => ∏ t ∈ d.support, coordinates x y t ^ d t) hA ?_ ?_ hcoeff
  · exact mul_nonneg (Finset.prod_nonneg fun i _ =>
      pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v (x i)) _)
      (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v y) _)
  · intro d h
    exact monomial_le v x y d m c (hd d h).1 (hd d h).2

/-- The vector estimate in the logarithmic form used for summation over places. -/
theorem log_bound (v : AbsoluteValue K ℝ) (x : ∀ i, D i → K) (y F : J → K)
    (p : J → MvPolynomial (Sigma D ⊕ J) K) (m : ℕ) (c : I → ℕ)
    (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) (hF : F ≠ 0)
    (heval : ∀ j, F j = MvPolynomial.eval (coordinates x y) (p j))
    (hd : ∀ j, HasDegrees (p j) m c) {A : ℝ} (hA : 0 < A)
    (hcoeff : ∀ j, (∑ d ∈ (p j).support, v ((p j).coeff d)) ≤ A ∨
      (IsNonarchimedean v ∧ ∀ d ∈ (p j).support, v ((p j).coeff d) ≤ A)) :
    Real.log (⨆ j, v (F j)) ≤
      m * (∑ i, (c i : ℝ) * Real.log (⨆ a, v (x i a))) +
      m * Real.log (⨆ j, v (y j)) + Real.log A := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hF
  letI : Nonempty J := ⟨j⟩
  have hprod : 0 < ∏ i, (⨆ a, v (x i a)) ^ (m * c i) :=
    Finset.prod_pos fun i _ => pow_pos (max_pos v (hx i)) _
  have hlast := pow_pos (max_pos v hy) m
  calc
    _ ≤ Real.log (A * ((∏ i, (⨆ a, v (x i a)) ^ (m * c i)) *
        (⨆ b, v (y b)) ^ m)) := by
      refine Real.log_le_log (max_pos v hF) (ciSup_le fun b => ?_)
      rw [heval b]
      exact eval_le v x y (p b) m c (hd b) hA.le (hcoeff b)
    _ = _ := by
      rw [Real.log_mul hA.ne' (mul_pos hprod hlast).ne',
        Real.log_mul hprod.ne' hlast.ne',
        Real.log_prod (fun i _ => (pow_pos (max_pos v (hx i)) (m * c i)).ne')]
      simp only [Real.log_pow, Nat.cast_mul, mul_assoc, ← Finset.mul_sum]
      exact add_comm _ _

/-- At a finite place, integrality removes the coefficient error entirely. -/
theorem log_bound_nonarch (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (x : ∀ i, D i → K) (y F : J → K)
    (p : J → MvPolynomial (Sigma D ⊕ J) K) (m : ℕ) (c : I → ℕ)
    (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) (hF : F ≠ 0)
    (heval : ∀ j, F j = MvPolynomial.eval (coordinates x y) (p j))
    (hd : ∀ j, HasDegrees (p j) m c)
    (hcoeff : ∀ j, ∀ d ∈ (p j).support, v ((p j).coeff d) ≤ 1) :
    Real.log (⨆ j, v (F j)) ≤
      m * (∑ i, (c i : ℝ) * Real.log (⨆ a, v (x i a))) +
      m * Real.log (⨆ j, v (y j)) := by
  simpa only [Real.log_one, add_zero] using
    log_bound v x y F p m c hx hy hF heval hd (A := 1) zero_lt_one
      (fun j => Or.inr ⟨hv, hcoeff j⟩)

end Q476.GeomLocal
