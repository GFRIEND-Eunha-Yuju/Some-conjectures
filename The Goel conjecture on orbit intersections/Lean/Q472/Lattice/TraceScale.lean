import Q472.FieldModel.Monic

/-!
Clear a denominator before bounding traces. The search enumerates a nonzero
integer and the lower coefficients of a monic polynomial together. It uses
only exact arithmetic and equality in the field.
-/

namespace Q472.Lattice.TraceScale

open Q472.FieldModel

variable {K : Type*} [Field K]

private theorem eval_cast (l : List ℤ) (y : K) :
    Lists.eval (l.map (fun a : ℤ => (a : K))) y =
      (Lists.poly l).eval₂ (algebraMap ℤ K) y := by
  induction l with
  | nil => simp [Lists.eval]
  | cons a l ih =>
    rw [List.map_cons, Lists.eval, ih, Lists.poly_cons, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] <;> simp

private def candidate (n : ℕ) : ℤ × List ℤ :=
  (Encodable.decode n).getD (0, [])

variable [_root_.NumberField K] [DecidableEq K]

private def test (x : K) (n : ℕ) : Bool :=
  decide ((candidate n).1 ≠ 0) &&
    decide (Lists.eval (((candidate n).2 ++ [1]).map (fun a : ℤ => (a : K)))
      (((candidate n).1 : K) * x) = 0)

private theorem test_iff (x : K) (n : ℕ) :
    test x n = true ↔ (candidate n).1 ≠ 0 ∧
      (Lists.poly ((candidate n).2 ++ [1])).eval₂ (algebraMap ℤ K)
        (((candidate n).1 : K) * x) = 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, eval_cast]

private theorem succeeds (x : K) : ∃ n, test x n = true := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (IsIntegral.of_finite ℚ x)
  rw [Submonoid.smul_def, zsmul_eq_mul] at hm
  obtain ⟨p, hp, hx⟩ := hm
  obtain ⟨l, hl⟩ := Monic.exists_list p hp
  refine ⟨Encodable.encode ((m : ℤ), l), ?_⟩
  have hc : candidate (Encodable.encode ((m : ℤ), l)) = ((m : ℤ), l) := by
    rw [candidate, Encodable.encodek, Option.getD_some]
  rw [test_iff, hc]
  refine ⟨nonZeroDivisors.coe_ne_zero m, ?_⟩
  change (Lists.poly (l ++ [1])).eval₂ (algebraMap ℤ K) (((m : ℤ) : K) * x) = 0
  rw [hl]
  exact hx

def scalar (x : K) : ℤ := (candidate (Nat.find (succeeds x))).1

def scale (x : K) : K := (scalar x : K)

theorem scale_eq (x : K) : scale x = (scalar x : K) := rfl

theorem scale_ne (x : K) : scale x ≠ 0 := by
  rw [scale_eq]
  exact Int.cast_ne_zero.mpr ((test_iff x _).mp (Nat.find_spec (succeeds x))).1

theorem scale_int (x : K) : IsIntegral ℤ (scale x) := by
  have h : IsIntegral ℤ (algebraMap ℤ K (scalar x)) := by apply isIntegral_algebraMap
  simpa [scale] using h

theorem cleared (x : K) : IsIntegral ℤ (scale x * x) :=
  ⟨Lists.poly ((candidate (Nat.find (succeeds x))).2 ++ [1]), Monic.monic _,
    ((test_iff x _).mp (Nat.find_spec (succeeds x))).2⟩

end Q472.Lattice.TraceScale
