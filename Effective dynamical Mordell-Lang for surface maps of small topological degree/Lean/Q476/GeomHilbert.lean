import Mathlib

/-!
Section 3 of Q476. The spaces indexed by m and j are the sections of
mA − jD on the surface and on D. The geometric inputs are exactness at
the middle space, an injection on D, and the two eventual Hilbert formulas.
-/

namespace Q476.GeomHilbert

/-- Restricting to D costs at most the dimension of the untwisted space on D. -/
theorem restriction_loss {K : Type*} [Field K]
    {Next Current Restricted Untwisted : Type*}
    [AddCommGroup Next] [Module K Next] [FiniteDimensional K Next]
    [AddCommGroup Current] [Module K Current] [FiniteDimensional K Current]
    [AddCommGroup Restricted] [Module K Restricted] [FiniteDimensional K Restricted]
    [AddCommGroup Untwisted] [Module K Untwisted] [FiniteDimensional K Untwisted]
    (inclusion : Next →ₗ[K] Current) (restriction : Current →ₗ[K] Restricted)
    (multiplication : Restricted →ₗ[K] Untwisted)
    (hexact : LinearMap.range inclusion = LinearMap.ker restriction)
    (hinj : Function.Injective multiplication) :
    Module.finrank K Current ≤ Module.finrank K Next + Module.finrank K Untwisted := by
  have bound : Module.finrank K (LinearMap.range restriction) ≤ Module.finrank K Untwisted :=
    (Submodule.finrank_le (LinearMap.range restriction)).trans
      (LinearMap.finrank_le_finrank_of_injective (f := multiplication) hinj)
  rw [← restriction.finrank_range_add_finrank_ker, ← hexact, Nat.add_comm]
  exact Nat.add_le_add inclusion.finrank_range_le bound

/-- Keep the loss on the right so that no subtraction is truncated in ℕ. -/
theorem iterated_loss (dimension : ℕ → ℕ) (bound : ℕ)
    (step : ∀ j, dimension j ≤ dimension (j + 1) + bound) (n : ℕ) :
    dimension 0 ≤ dimension n + n * bound := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      dimension 0 ≤ dimension n + n * bound := ih
      _ ≤ (dimension (n + 1) + bound) + n * bound := Nat.add_le_add (step n) le_rfl
      _ = dimension (n + 1) + (n + 1) * bound := by ring

/-- Above the displayed cutoff the quadratic dominates m plus its constant term. -/
theorem eventually_positive_quadratic (quadratic linear constant : ℝ)
    (hquadratic : 0 < quadratic) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < quadratic * (m : ℝ) ^ 2 + linear * m + constant := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((1 - linear) / quadratic) (-constant))
  refine ⟨N, ?_⟩
  intro m hm
  have cutoff := lt_of_lt_of_le hN (Nat.cast_le.mpr hm : (N : ℝ) ≤ (m : ℝ))
  have first : (1 - linear) / quadratic < (m : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) cutoff
  have second : -constant < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) cutoff
  have slope : 1 ≤ (m : ℝ) * quadratic + linear := by
    linarith only [(div_lt_iff₀ hquadratic).mp first]
  calc
    (0 : ℝ) < 1 * (m : ℝ) + constant := by linarith only [second]
    _ ≤ ((m : ℝ) * quadratic + linear) * m + constant :=
      add_le_add (mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg m)) le_rfl
    _ = _ := by ring

/-- Numerical form of the surface estimate after m(a+1) restrictions. -/
theorem eventually_positive_dimension (surface : ℕ → ℕ → ℕ) (divisor : ℕ → ℕ)
    (a : ℕ) (surfaceQuadratic surfaceLinear surfaceConstant divisorLinear divisorConstant : ℝ)
    (step : ∀ m j, surface m j ≤ surface m (j + 1) + divisor m)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (surface m 0 : ℝ) = surfaceQuadratic * (m : ℝ) ^ 2 + surfaceLinear * m + surfaceConstant ∧
      (divisor m : ℝ) = divisorLinear * m + divisorConstant)
    (leading : 0 < surfaceQuadratic - ((a : ℝ) + 1) * divisorLinear) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < surface m (m * (a + 1)) := by
  obtain ⟨start, formulas⟩ := hilbert
  obtain ⟨cutoff, positive⟩ := eventually_positive_quadratic
    (surfaceQuadratic - ((a : ℝ) + 1) * divisorLinear)
    (surfaceLinear - ((a : ℝ) + 1) * divisorConstant) surfaceConstant leading
  refine ⟨max start cutoff, ?_⟩
  intro m hm
  obtain ⟨hstart, hcutoff⟩ := max_le_iff.mp hm
  obtain ⟨hsurface, hdivisor⟩ := formulas m hstart
  have strict : (m : ℝ) * ((a : ℝ) + 1) * (divisor m : ℝ) < (surface m 0 : ℝ) := by
    rw [hsurface, hdivisor, ← sub_pos]
    calc
      (0 : ℝ) < (surfaceQuadratic - ((a : ℝ) + 1) * divisorLinear) * (m : ℝ) ^ 2 +
          (surfaceLinear - ((a : ℝ) + 1) * divisorConstant) * m + surfaceConstant :=
        positive m hcutoff
      _ = _ := by ring
  have strictNat : m * (a + 1) * divisor m < surface m 0 := by exact_mod_cast strict
  have loss := iterated_loss (surface m) (divisor m) (step m) (m * (a + 1))
  by_contra h
  rw [Nat.eq_zero_of_not_pos h, zero_add] at loss
  exact (not_lt_of_ge loss) strictNat

/-- In Section 3 the leading coefficients are A²/2 on the graph and A·D on D.
The multiplication maps on D come from powers of the second hyperplane section. -/
theorem eventually_nonzero_section {K : Type*} [Field K]
    (sectionSpace onDivisor : ℕ → ℕ → Type*)
    [∀ m j, AddCommGroup (sectionSpace m j)] [∀ m j, Module K (sectionSpace m j)]
    [∀ m j, FiniteDimensional K (sectionSpace m j)]
    [∀ m j, AddCommGroup (onDivisor m j)] [∀ m j, Module K (onDivisor m j)]
    [∀ m j, FiniteDimensional K (onDivisor m j)]
    (inclusion : ∀ m j, sectionSpace m (j + 1) →ₗ[K] sectionSpace m j)
    (restriction : ∀ m j, sectionSpace m j →ₗ[K] onDivisor m j)
    (multiplication : ∀ m j, onDivisor m j →ₗ[K] onDivisor m 0)
    (hexact : ∀ m j, LinearMap.range (inclusion m j) = LinearMap.ker (restriction m j))
    (hinj : ∀ m j, Function.Injective (multiplication m j))
    (a : ℕ) (surfaceQuadratic surfaceLinear surfaceConstant divisorLinear divisorConstant : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank K (sectionSpace m 0) : ℝ) =
        surfaceQuadratic * (m : ℝ) ^ 2 + surfaceLinear * m + surfaceConstant ∧
      (Module.finrank K (onDivisor m 0) : ℝ) = divisorLinear * m + divisorConstant)
    (leading : 0 < surfaceQuadratic - ((a : ℝ) + 1) * divisorLinear) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ s : sectionSpace m (m * (a + 1)), s ≠ 0 := by
  obtain ⟨N, positive⟩ := eventually_positive_dimension
    (fun m j => Module.finrank K (sectionSpace m j))
    (fun m => Module.finrank K (onDivisor m 0))
    a surfaceQuadratic surfaceLinear surfaceConstant divisorLinear divisorConstant
    (fun m j => restriction_loss (inclusion m j) (restriction m j) (multiplication m j)
      (hexact m j) (hinj m j)) hilbert leading
  refine ⟨N, ?_⟩
  intro m hm
  exact Module.finrank_pos_iff_exists_ne_zero.mp (positive m hm)

end Q476.GeomHilbert
