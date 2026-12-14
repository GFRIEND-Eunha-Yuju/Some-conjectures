import Mathlib

/-!
# Homogeneous separation from an arbitrary monic equation on a cone

The coefficients of the equation may be inhomogeneous and of arbitrarily
large degree. On the ray through the point to separate, both pencil forms
vanish identically. The coefficient in degree r is then the monic term alone.
-/

namespace Q476.GeomPencilHomogeneous

open MvPolynomial

variable {K ι : Type*} [Field K]

noncomputable def ray (F : MvPolynomial ι K) (x : ι → K) : Polynomial K :=
  ∑ i ∈ Finset.range (F.totalDegree + 1),
    Polynomial.monomial i (eval x (homogeneousComponent i F))

theorem eval_ray (F : MvPolynomial ι K) (x : ι → K) (t : K) :
    Polynomial.eval t (ray F x) = eval (t • x) F := by
  calc
    _ = ∑ i ∈ Finset.range (F.totalDegree + 1),
        eval (t • x) (homogeneousComponent i F) := by
      change (Polynomial.evalRingHom t) (ray F x) = _
      rw [ray, map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      change Polynomial.eval t (Polynomial.monomial i _) = _
      rw [Polynomial.eval_monomial, (homogeneousComponent_isHomogeneous i F).eval_smul,
        mul_comm]
    _ = _ := by rw [← map_sum, sum_homogeneousComponent]

theorem coeff_ray (F : MvPolynomial ι K) (x : ι → K) (r : ℕ) :
    (ray F x).coeff r = eval x (homogeneousComponent r F) := by
  rw [ray, Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
  · simp
  · intro i _ hi
    simp [Polynomial.coeff_monomial, Ne.symm hi]
  · intro h
    rw [Finset.mem_range] at h
    have hlt : F.totalDegree < r := by omega
    rw [homogeneousComponent_eq_zero r F hlt, map_zero, map_zero, Polynomial.coeff_zero]

theorem vanishes_on_cone [Infinite K] (C : Set (ι → K))
    (cone : ∀ q ∈ C, ∀ t : K, t • q ∈ C) (F : MvPolynomial ι K)
    (hF : ∀ q ∈ C, eval q F = 0) (r : ℕ) :
    ∀ q ∈ C, eval q (homogeneousComponent r F) = 0 := by
  intro q hq
  have hz : ray F q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_ray, hF _ (cone q hq t), Polynomial.eval_zero]
  rw [← coeff_ray, hz, Polynomial.coeff_zero]

private theorem pencil_eval (b c : MvPolynomial ι K) (q : ι → K)
    (P : MvPolynomial (Fin 2) K) :
    eval q (aeval ![b, c] P) = eval ![eval q b, eval q c] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i hu =>
    rw [map_mul, map_mul, map_mul, hu, aeval_X, eval_X]
    fin_cases i <;> rfl

private theorem leading_on_ray [Infinite K] {r : ℕ} (u : K) (v : Fin r → K)
    (F : MvPolynomial ι K) (p : ι → K)
    (h : ∀ t : K, eval (t • p) F = u * t ^ r + ∑ i : Fin r, v i * t ^ i.val) :
    eval p (homogeneousComponent r F) = u := by
  have heq : ray F p =
      Polynomial.monomial r u + ∑ i : Fin r, Polynomial.monomial i.val (v i) := by
    apply Polynomial.funext
    intro t
    rw [eval_ray, h]
    change _ = (Polynomial.evalRingHom t) (_ + _)
    rw [map_add, map_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
    · change u * t ^ r = Polynomial.eval t (Polynomial.monomial r u)
      rw [Polynomial.eval_monomial]
    · intro i _
      change v i * t ^ i.val = Polynomial.eval t (Polynomial.monomial i.val (v i))
      rw [Polynomial.eval_monomial]
  rw [← coeff_ray, heq, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  have hzero : (∑ i : Fin r, (Polynomial.monomial i.val (v i)).coeff r) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    simp [Polynomial.coeff_monomial, i.isLt.ne.symm]
  rw [hzero, add_zero]
  simp

/-- The given monic relation is required only as an equality of values.
No hypothesis is made on the total degrees of its coefficients. -/
theorem exists_separator [Infinite K] (C : Set (ι → K))
    (cone : ∀ q ∈ C, ∀ t : K, t • q ∈ C) (p : ι → K)
    (a b c : MvPolynomial ι K) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1)
    (hpa : eval p a ≠ 0) (hpb : eval p b = 0) (hpc : eval p c = 0)
    {r : ℕ} (P : Fin r → MvPolynomial (Fin 2) K)
    (rel : ∀ q ∈ C, eval q a ^ r +
      ∑ i : Fin r, eval ![eval q b, eval q c] (P i) * eval q a ^ i.val = 0) :
    ∃ F : MvPolynomial ι K, F.IsHomogeneous r ∧ eval p F ≠ 0 ∧
      ∀ q ∈ C, eval q F = 0 := by
  let G := a ^ r + ∑ i : Fin r, aeval ![b, c] (P i) * a ^ i.val
  have formula (q : ι → K) :
      eval q G = eval q a ^ r +
        ∑ i : Fin r, eval ![eval q b, eval q c] (P i) * eval q a ^ i.val := by
    simp only [G, map_add, map_pow, map_sum, map_mul, pencil_eval]
  refine ⟨homogeneousComponent r G, homogeneousComponent_isHomogeneous r G, ?_,
    vanishes_on_cone C cone G (fun q hq => (formula q).trans (rel q hq)) r⟩
  have hlead : eval p (homogeneousComponent r G) = eval p a ^ r := by
    refine leading_on_ray (eval p a ^ r)
      (fun i : Fin r => eval ![0, 0] (P i) * eval p a ^ i.val) G p ?_
    intro t
    rw [formula, ha.eval_smul, hb.eval_smul, hc.eval_smul, hpb, hpc, pow_one, mul_zero]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
    · rw [mul_pow, mul_comm]
    · intro i _
      rw [mul_pow, mul_comm (t ^ i.val), mul_assoc]
  rw [hlead]
  exact pow_ne_zero r hpa

end Q476.GeomPencilHomogeneous
