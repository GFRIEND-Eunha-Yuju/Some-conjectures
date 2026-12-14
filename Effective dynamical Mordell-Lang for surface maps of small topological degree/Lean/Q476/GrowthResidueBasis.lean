import Mathlib

/-! A finite residue test for an integral basis with a known common denominator. -/

namespace Q476.Growth

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- Euclidean division gives a residue in the half-open range even for negative numerators. -/
private theorem integer_residue (D : ℕ) (hD : 0 < D) (z : ℤ) :
    ∃ q : ℤ, ∃ c : Fin D, (z : ℚ) = (c.val : ℚ) + (D : ℚ) * (q : ℚ) := by
  have nonneg := Int.emod_nonneg z (show (D : ℤ) ≠ 0 by omega)
  have upper := Int.emod_lt_of_pos z (show (0 : ℤ) < D by omega)
  refine ⟨z / D, ⟨(z % D).toNat, by omega⟩, ?_⟩
  have split : z = ((z % D).toNat : ℤ) + (D : ℤ) * (z / D) := by
    rw [Int.toNat_of_nonneg nonneg]
    exact (Int.emod_add_mul_ediv z D).symm
  change (z : ℚ) = ((z % D).toNat : ℚ) + (D : ℚ) * ((z / D : ℤ) : ℚ)
  exact_mod_cast split

/-- Subtracting the integral part of each coordinate leaves an integral element
    whose scaled coordinates are the residues checked by the test. -/
theorem integral_coordinates_of_residue_test (b : Module.Basis (Fin r) ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) (D : ℕ) (hD : 0 < D)
    (den : ∀ x : K, IsIntegral ℤ x → ∀ i, ∃ z : ℤ, (D : ℚ) * b.repr x i = z)
    (test : ∀ c : Fin r → Fin D, ∀ x : K, IsIntegral ℤ x →
      (∀ i, (D : ℚ) * b.repr x i = ((c i).val : ℚ)) → ∀ i, (c i).val = 0)
    (x : K) (hx : IsIntegral ℤ x) : ∀ i, ∃ z : ℤ, b.repr x i = z := by
  choose z hz using den x hx
  choose q c hq using fun i => integer_residue D hD (z i)
  let correction := ∑ i, (q i : ℚ) • b i
  have integral : IsIntegral ℤ correction := by
    change (∑ i, (q i : ℚ) • b i) ∈ integralClosure ℤ K
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_intCast]
    have hqi : IsIntegral ℤ (q i : K) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := q i))
    exact hqi.mul (hb i)
  have coordinates (i : Fin r) : b.repr correction i = (q i : ℚ) :=
    congrFun (b.repr_sum_self (fun j => (q j : ℚ))) i
  have zero : ∀ i, (c i).val = 0 := by
    apply test c (x - correction) (hx.sub integral)
    intro i
    rw [map_sub, Finsupp.sub_apply, coordinates i, mul_sub, hz i, hq i,
      add_sub_cancel_right]
  intro i
  refine ⟨q i, mul_left_cancel₀ (show (D : ℚ) ≠ 0 by positivity) ?_⟩
  rw [hz i, hq i, zero i, Nat.cast_zero, zero_add]

/-- It suffices to check integrality on the explicitly enumerated residue sums. -/
theorem integral_coordinates_of_residue_sum (b : Module.Basis (Fin r) ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) (D : ℕ) (hD : 0 < D)
    (den : ∀ x : K, IsIntegral ℤ x → ∀ i, ∃ z : ℤ, (D : ℚ) * b.repr x i = z)
    (test : ∀ c : Fin r → Fin D, IsIntegral ℤ (∑ i, (((c i).val : ℚ) / D) • b i) →
      ∀ i, (c i).val = 0)
    (x : K) (hx : IsIntegral ℤ x) : ∀ i, ∃ z : ℤ, b.repr x i = z := by
  refine integral_coordinates_of_residue_test b hb D hD den ?_ x hx
  intro c u hu coordinates
  apply test c
  have values (i : Fin r) : b.repr u i = ((c i).val : ℚ) / D :=
    (eq_div_iff (by positivity : (D : ℚ) ≠ 0)).mpr ((mul_comm _ _).trans (coordinates i))
  rw [← b.sum_repr u] at hu
  simp_rw [values] at hu
  exact hu

end Q476.Growth
