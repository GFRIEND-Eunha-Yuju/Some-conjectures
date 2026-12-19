import Mathlib

namespace Q478.Arith

open Polynomial

theorem scaleRoots_integer_lift (p : ℚ[X]) (hp : p.Monic) (D : ℕ)
    (h : ∀ i : ℕ, ∃ z : ℤ, p.coeff i * (D : ℚ) = (z : ℚ)) :
    ∃ q : ℤ[X], q.map (algebraMap ℤ ℚ) = p.scaleRoots (D : ℚ) ∧ q.Monic := by
  have hl : p.scaleRoots (D : ℚ) ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨z, hz⟩ := h i
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hi).ne'
      refine ⟨z * (D : ℤ) ^ k, ?_⟩
      rw [coeff_scaleRoots, hk, pow_succ', ← mul_assoc, hz]
      simp
    · exact ⟨1, by rw [map_one, coeff_scaleRoots_natDegree, hp.leadingCoeff]⟩
    · exact ⟨0, by rw [map_zero, coeff_scaleRoots, coeff_eq_zero_of_natDegree_lt hi, zero_mul]⟩
  obtain ⟨q, hq, _, hm⟩ := lifts_and_degree_eq_and_monic hl
    ((monic_scaleRoots_iff (p := p) (D : ℚ)).mpr hp)
  exact ⟨q, hq, hm⟩

theorem scaled_generator_integral {K : Type} [Field K] [NumberField K] (α : K) (D : ℕ)
    (h : ∀ i : ℕ, ∃ z : ℤ, (minpoly ℚ α).coeff i * (D : ℚ) = (z : ℚ)) :
    IsIntegral ℤ ((D : ℚ) • α) := by
  obtain ⟨q, hq, hm⟩ := scaleRoots_integer_lift (minpoly ℚ α)
    (minpoly.monic (Algebra.IsIntegral.isIntegral α)) D h
  refine ⟨q, hm, ?_⟩
  change aeval ((D : ℚ) • α) q = 0
  rw [← aeval_map_algebraMap ℚ, hq, scaleRoots_aeval_smul, minpoly.aeval, smul_zero]

end Q478.Arith
