import Q472.Spectrum.Split
import Q472.Spectrum.Stable

/-!
For a split operator the orbit after the dimension bound has only nonzero
primary roots. The family is empty if the whole orbit dies out. The matching
step can therefore use a shift independent of the chosen decomposition.
-/

namespace Q472.Spectrum.Shift

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem shift_commutes (A : Module.End K V) (a : K) (d k : ℕ) (x : V) :
    ((A - a • 1) ^ d) ((A ^ k) x) = (A ^ k) (((A - a • 1) ^ d) x) := by
  have hc : Commute (A - a • 1) A := by
    show (A - a • 1) * A = A * (A - a • 1)
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [← Module.End.mul_apply, (hc.pow_pow d k).eq, Module.End.mul_apply]

/-- Shifting preserves the last nonzero vector of a primary chain up to
multiplication by a nonzero scalar. -/
theorem last_after_shift (A : Module.End K V) {a : K} (ha : a ≠ 0)
    (x : V) (d k : ℕ) (hlast : ((A - a • 1) ^ d) x ≠ 0)
    (hnext : ((A - a • 1) ^ (d + 1)) x = 0) :
    ((A - a • 1) ^ d) ((A ^ k) x) ≠ 0 := by
  have heig : A (((A - a • 1) ^ d) x) = a • (((A - a • 1) ^ d) x) := by
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply] at hnext
    exact sub_eq_zero.mp hnext
  rw [shift_commutes]
  induction k with
  | zero => simpa using hlast
  | succ k ih =>
    rw [pow_succ A k, Module.End.mul_apply, heig, map_smul]
    exact smul_ne_zero ha ih

variable [FiniteDimensional K V]

/-- The dimension is a uniform cutoff even for singular operators. -/
theorem finrank_data (A : Module.End K V) (z : V) (hsplit : A.charpoly.Splits) :
    ∃ (s : Finset K) (x : K → V) (d : K → ℕ),
      (A ^ (Module.finrank K V)) z = ∑ a ∈ s, x a ∧
      ∀ a ∈ s, a ≠ 0 ∧ ((A - a • 1) ^ d a) (x a) ≠ 0 ∧
        ((A - a • 1) ^ (d a + 1)) (x a) = 0 := by
  classical
  obtain ⟨t, y, d, hsum, hd⟩ := Split.primary_decomposition A z hsplit
  refine ⟨t.erase 0, fun a => (A ^ (Module.finrank K V)) (y a), d, ?_, ?_⟩
  · rw [hsum, map_sum]
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 t) ?_
    intro a ha hnot
    have ha0 : a = 0 := by
      by_contra hne
      exact hnot (Finset.mem_erase.mpr ⟨hne, ha⟩)
    subst a
    have hzero : (A ^ (d 0 + 1)) (y 0) = 0 := by
      simpa using (hd 0 ha).2.2
    apply Stable.shift_finrank A (y 0) (d 0 + 1)
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_comm (d 0 + 1),
      pow_add, Module.End.mul_apply, hzero, map_zero]
  · intro a ha
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp ha
    refine ⟨hne, last_after_shift A hne (y a) (d a) (Module.finrank K V)
      (hd a hi).2.1 (hd a hi).2.2, ?_⟩
    rw [shift_commutes, (hd a hi).2.2, map_zero]

theorem exists_data (A : Module.End K V) (z : V) (hsplit : A.charpoly.Splits) :
    ∃ (k : ℕ) (s : Finset K) (x : K → V) (d : K → ℕ),
      (A ^ k) z = ∑ a ∈ s, x a ∧
      ∀ a ∈ s, a ≠ 0 ∧ ((A - a • 1) ^ d a) (x a) ≠ 0 ∧
        ((A - a • 1) ^ (d a + 1)) (x a) = 0 :=
  ⟨Module.finrank K V, finrank_data A z hsplit⟩

end Q472.Spectrum.Shift
