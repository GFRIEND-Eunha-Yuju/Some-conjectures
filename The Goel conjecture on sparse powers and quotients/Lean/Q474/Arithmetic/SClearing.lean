import Q474.Decision.SIntegerCriterion
import Q474.Decision.LocalData
import Mathlib.RingTheory.Localization.Integral

/-! Replace the S-integral test by a single congruence over the maximal
order. The clearing power is a unit at each place outside the original S. -/
namespace Q474.Arithmetic
open IsDedekindDomain NumberField Q474.Decision
open scoped nonZeroDivisors

variable {K ι : Type*} [Field K] [NumberField K]

theorem clear_single (x : K) :
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (IsIntegral.of_finite ℚ x)
  have hne : m.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.property
  have hi : IsIntegral ℤ ((m.val : K) * x) := by
    simpa only [Submonoid.smul_def, zsmul_eq_mul] using hm
  refine ⟨m.val.natAbs, Int.natAbs_pos.mpr hne, ?_⟩
  rcases le_total 0 m.val with h | h
  · have he : (m.val.natAbs : ℤ) = m.val := by omega
    rw [← Int.cast_natCast, he]
    exact hi
  · have he : (m.val.natAbs : ℤ) = -m.val := by omega
    rw [← Int.cast_natCast, he, Int.cast_neg, neg_mul]
    exact hi.neg

theorem clear_finite (s : Finset K) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ s, IsIntegral ℤ ((D : K) * x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨A, ha, hA⟩ := ih
    obtain ⟨B, hb, hB⟩ := clear_single x
    have hi (d : ℕ) : IsIntegral ℤ (d : K) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (d : ℤ)))
    refine ⟨A * B, Nat.mul_pos ha hb, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [Nat.cast_mul, mul_assoc]
      exact (hi A).mul hB
    · rw [Nat.cast_mul, mul_comm (A : K), mul_assoc]
      exact (hi B).mul (hA y hy)

variable [Fintype ι]

theorem clear_series (cs : ι → List K) (b : ι → K) :
    ∃ D : ℕ, 0 < D ∧ (∀ i, IsIntegral ℤ ((D : K) * b i)) ∧
      ∀ i, ∀ c ∈ cs i, IsIntegral ℤ ((D : K) * c) := by
  classical
  obtain ⟨D, hD, h⟩ := clear_finite
    (Finset.univ.biUnion fun i => insert (b i) (cs i).toFinset)
  refine ⟨D, hD, fun i => h _ ?_, fun i c hc => h _ ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_insert_of_mem (List.mem_toFinset.mpr hc)⟩

omit [Fintype ι] in
theorem mul_support_pow_iff (z : 𝓞 K) (e : ℕ) (x : K) :
    (z : K) ^ e * x ∈ (placeSupport z).integer K ↔ x ∈ (placeSupport z).integer K := by
  change (∀ v : HeightOneSpectrum (𝓞 K), z ∉ v.asIdeal →
    v.valuation K ((z : K) ^ e * x) ≤ 1) ↔
    ∀ v : HeightOneSpectrum (𝓞 K), z ∉ v.asIdeal → v.valuation K x ≤ 1
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  have hu : v.valuation K (z : K) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := v)).mpr hv
  rw [map_mul, map_pow, hu, one_pow, one_mul]

omit [NumberField K] in
theorem scaled_expSum (z : K) (D : ℕ) (cs : ι → List K) (b : ι → K)
    (Z : ι → List (𝓞 K)) (B : ι → 𝓞 K)
    (hZ : ∀ i, (Z i).map (algebraMap (𝓞 K) K) = (cs i).map (fun c => (D : K) * c))
    (hB : ∀ i, (B i : K) = z * b i) (m : ℕ) :
    algebraMap (𝓞 K) K (expSum Z B m) = (D : K) * (z ^ m * expSum cs b m) := by
  rw [← expSum_map, expSum, expSum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hZ, horner_scale]
  change _ * (B i : K) ^ m = _
  rw [hB, mul_pow, mul_assoc, mul_left_comm (horner _ _) (z ^ m)]

end Q474.Arithmetic
