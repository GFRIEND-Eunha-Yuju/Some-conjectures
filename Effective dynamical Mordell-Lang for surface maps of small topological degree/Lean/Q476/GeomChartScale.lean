import Mathlib
import Q476.GeomGraded

/-!
# Q476. Multihomogeneous evaluation on projective charts

Every monomial in the support has the same degree in each block. Scaling
may use zero scalars for the evaluation identity. For equivalence of zero
sets only nonzero scalars are used.
-/

namespace Q476.GeomChartScale

open GeomLocal

variable {L I J : Type*} [Field L] {D : I → Type*}
    [Fintype I] [∀ i, Fintype (D i)] [Fintype J]

theorem monomial_weight (d : (Sigma D ⊕ J) →₀ ℕ) {degree : I → ℕ} {m : ℕ}
    (hd : ∀ i, (∑ a, d (Sum.inl ⟨i, a⟩)) = degree i)
    (hm : (∑ j, d (Sum.inr j)) = m) (s : I → L) (t : L) :
    (∏ u ∈ d.support, coordinates (D := D) (fun i _ => s i) (fun _ : J => t) u ^ d u) =
      (∏ i, s i ^ degree i) * t ^ m := by
  change d.prod (fun u k =>
    coordinates (D := D) (fun i _ => s i) (fun _ : J => t) u ^ k) = _
  rw [Finsupp.prod_pow, Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    change (∏ a : D i, s i ^ d (Sum.inl ⟨i, a⟩)) = s i ^ degree i
    rw [Finset.prod_pow_eq_pow_sum, hd i]
  · change (∏ j, t ^ d (Sum.inr j)) = t ^ m
    rw [Finset.prod_pow_eq_pow_sum, hm]

theorem monomial_scale (d : (Sigma D ⊕ J) →₀ ℕ) {degree : I → ℕ} {m : ℕ}
    (hd : ∀ i, (∑ a, d (Sum.inl ⟨i, a⟩)) = degree i)
    (hm : (∑ j, d (Sum.inr j)) = m)
    (x : ∀ i, D i → L) (y : J → L) (s : I → L) (t : L) :
    (∏ u ∈ d.support, coordinates (D := D) (fun i => s i • x i) (t • y) u ^ d u) =
      ((∏ i, s i ^ degree i) * t ^ m) *
        ∏ u ∈ d.support, coordinates x y u ^ d u := by
  have split (u : Sigma D ⊕ J) :
      coordinates (D := D) (fun i => s i • x i) (t • y) u =
        coordinates (D := D) (fun i _ => s i) (fun _ : J => t) u * coordinates x y u := by
    cases u <;> rfl
  simp only [split, mul_pow, Finset.prod_mul_distrib, monomial_weight d hd hm s t]

theorem eval_scale (p : MvPolynomial (Sigma D ⊕ J) L) {degree : I → ℕ} {m : ℕ}
    (hp : GeomGraded.HasDegrees p degree m)
    (x : ∀ i, D i → L) (y : J → L) (s : I → L) (t : L) :
    MvPolynomial.eval (coordinates (D := D) (fun i => s i • x i) (t • y)) p =
      ((∏ i, s i ^ degree i) * t ^ m) * MvPolynomial.eval (coordinates x y) p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  change p.coeff d *
      (∏ u ∈ d.support, coordinates (D := D) (fun i => s i • x i) (t • y) u ^ d u) =
    _ * (p.coeff d * ∏ u ∈ d.support, coordinates x y u ^ d u)
  rw [monomial_scale d (hp d hd).1 (hp d hd).2 x y s t, mul_left_comm]

theorem eval_scale_eq_zero_iff (p : MvPolynomial (Sigma D ⊕ J) L)
    {degree : I → ℕ} {m : ℕ} (hp : GeomGraded.HasDegrees p degree m)
    (x : ∀ i, D i → L) (y : J → L) (s : I → L) (t : L)
    (hs : ∀ i, s i ≠ 0) (ht : t ≠ 0) :
    MvPolynomial.eval (coordinates (D := D) (fun i => s i • x i) (t • y)) p = 0 ↔
      MvPolynomial.eval (coordinates x y) p = 0 := by
  have hprod : (∏ i, s i ^ degree i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hs i))
  rw [eval_scale p hp x y s t, mul_eq_zero]
  exact or_iff_right (mul_ne_zero hprod (pow_ne_zero m ht))

/-- In each block the pivot may be chosen independently of all others. -/
theorem eval_normalized_eq_zero_iff (p : MvPolynomial (Sigma D ⊕ J) L)
    {degree : I → ℕ} {m : ℕ} (hp : GeomGraded.HasDegrees p degree m)
    (x : ∀ i, D i → L) (y : J → L) (pivot : ∀ i, D i) (j : J)
    (hx : ∀ i, x i (pivot i) ≠ 0) (hy : y j ≠ 0) :
    MvPolynomial.eval (coordinates (D := D)
      (fun i a => x i a / x i (pivot i)) (fun b => y b / y j)) p = 0 ↔
      MvPolynomial.eval (coordinates x y) p = 0 := by
  have left : (fun i a => x i a / x i (pivot i)) =
      (fun i => (x i (pivot i))⁻¹ • x i) := by
    funext i a
    exact div_eq_inv_mul _ _
  have right : (fun b => y b / y j) = (y j)⁻¹ • y := by
    funext b
    exact div_eq_inv_mul _ _
  rw [left, right]
  exact eval_scale_eq_zero_iff p hp x y _ _ (fun i => inv_ne_zero (hx i)) (inv_ne_zero hy)

end Q476.GeomChartScale
