import Q472.Decision.Solver

/-!
The rational coordinate equations on a parametrized line can be passed to
the integer solver after clearing denominators. Both lists use ascending
degree order. The input here is the list of rational coefficients itself.
-/

namespace Q472.Residual.Clear

open Decision.Solver

def eval : List ℚ → ℤ → ℚ
  | [], _ => 0
  | a :: p, t => a + (t : ℚ) * eval p t

/-- Pass the preceding denominator product down the list and return the
remaining product with the coefficients. This visits each entry once. -/
private def collect : List ℚ → ℕ → ℕ × List ℤ
  | [], _ => (1, [])
  | a :: p, d =>
    let tail := collect p (d * a.den)
    (a.den * tail.1, (a.num * (d : ℤ) * (tail.1 : ℤ)) :: tail.2)

def coeffs (p : List ℚ) : List ℤ := (collect p 1).2

private theorem collect_spec (p : List ℚ) (d : ℕ) (t : ℤ) :
    ((collect p d).1 : ℚ) ≠ 0 ∧
    (horner (collect p d).2 t : ℚ) = (d : ℚ) * ((collect p d).1 : ℚ) * eval p t := by
  induction p generalizing d with
  | nil => simp [collect, horner, eval]
  | cons a p ih =>
    obtain ⟨hne, hval⟩ := ih (d * a.den)
    have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hnum : (a.num : ℚ) = a * (a.den : ℚ) :=
      (div_eq_iff hd).mp (Rat.num_div_den a)
    simp only [collect, horner, eval, Nat.cast_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    refine ⟨mul_ne_zero hd hne, ?_⟩
    rw [hval, hnum, Nat.cast_mul]
    ring

theorem coeffs_iff (p : List ℚ) (t : ℤ) :
    Decision.Solver.horner (coeffs p) t = 0 ↔ eval p t = 0 := by
  obtain ⟨hne, hval⟩ := collect_spec p 1 t
  have h : (horner (collect p 1).2 t : ℚ) = 0 ↔ eval p t = 0 := by
    rw [hval, Nat.cast_one, one_mul, mul_eq_zero, or_iff_right hne]
  simpa only [coeffs, Int.cast_eq_zero] using h

end Q472.Residual.Clear
