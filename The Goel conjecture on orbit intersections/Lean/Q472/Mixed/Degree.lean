import Mathlib

/-!
Section 4. Take a polynomial coordinate `p` of maximal positive degree.
The matching coordinate `q` after one linear step has degree at most that
of `p`. The orbit argument supplies infinitely many distinct parameters.
-/

namespace Q472.Mixed.Degree

theorem affine_of_infinite_agreement (p R q : Polynomial ℚ) (x : ℕ → ℚ)
    (hp : 0 < p.natDegree) (hq : q.natDegree ≤ p.natDegree)
    (heval : ∀ n, p.eval (R.eval (x n)) = q.eval (x n))
    (hinf : Set.Infinite (Set.range x)) :
    ∃ a b : ℚ, ∀ t : ℚ, R.eval t = a * t + b := by
  have hcomp : p.comp R = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ hinf
    rintro _ ⟨n, rfl⟩
    change (p.comp R).eval (x n) = q.eval (x n)
    rw [Polynomial.eval_comp, heval]
  have hdeg : R.natDegree ≤ 1 := by
    refine Nat.le_of_mul_le_mul_left ?_ hp
    rw [← Polynomial.natDegree_comp, hcomp, mul_one]
    exact hq
  obtain ⟨a, b, hR⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  refine ⟨a, b, fun t => ?_⟩
  rw [hR, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C]

/-- A constant parameter update would leave at most two values in the orbit. -/
theorem nonzero_slope_of_infinite_orbit (p R q : Polynomial ℚ) (x : ℕ → ℚ)
    (hp : 0 < p.natDegree) (hq : q.natDegree ≤ p.natDegree)
    (heval : ∀ n, p.eval (R.eval (x n)) = q.eval (x n))
    (hinf : Set.Infinite (Set.range x))
    (hstep : ∀ n, x (n + 1) = R.eval (x n)) :
    ∃ a b : ℚ, a ≠ 0 ∧ ∀ n, x (n + 1) = a * x n + b := by
  obtain ⟨a, b, hR⟩ := affine_of_infinite_agreement p R q x hp hq heval hinf
  have hrec : ∀ n, x (n + 1) = a * x n + b :=
    fun n => (hstep n).trans (hR (x n))
  refine ⟨a, b, ?_, hrec⟩
  intro ha
  refine hinf (((Set.finite_singleton b).insert (x 0)).subset ?_)
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ n =>
    have hb : x (n + 1) = b := by simpa [ha] using hrec n
    exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hb)

end Q472.Mixed.Degree
