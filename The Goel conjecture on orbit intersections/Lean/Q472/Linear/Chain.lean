import Mathlib

/-!
# Independence of one Jordan chain

In §3 take `T` to be the nilpotent part of a primary block and `x` the
projection of the starting vector. Only the last nonzero iterate and the
following zero are needed. Independence across different primary spaces
is a separate step.
-/

namespace Q472.Linear.Chain

/-- The vectors from the starting vector through its last nonzero iterate
are linearly independent. -/
theorem linearIndependent_pow_apply {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (T : Module.End K V) (x : V) (d : ℕ)
    (hlast : (T ^ d) x ≠ 0) (hnext : (T ^ (d + 1)) x = 0) :
    LinearIndependent K (fun j : Fin (d + 1) => (T ^ j.val) x) := by
  classical
  by_contra h
  obtain ⟨c, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h
  let support := Finset.univ.filter (fun j : Fin (d + 1) => c j ≠ 0)
  have hs : support.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i := support.min' hs
  have hi : c i ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hs)).2
  have hi_le : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  -- Move the first nonzero coefficient to the last nonzero iterate.
  have hshift := congrArg (fun y => (T ^ (d - i.val)) y) hsum
  simp only [map_sum, map_smul, map_zero] at hshift
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hshift
  · rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hi_le] at hshift
    exact smul_ne_zero hi hlast hshift
  · intro k _ hki
    by_cases hk : c k = 0
    · rw [hk, zero_smul]
    have hle : i ≤ k :=
      support.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    have hlt : i.val < k.val := show i < k from lt_of_le_of_ne hle (Ne.symm hki)
    have hexp : d - i.val + k.val = (k.val - i.val - 1) + (d + 1) := by
      omega
    rw [← Module.End.mul_apply, ← pow_add, hexp, pow_add T _ (d + 1),
      Module.End.mul_apply, hnext, map_zero, smul_zero]

end Q472.Linear.Chain
