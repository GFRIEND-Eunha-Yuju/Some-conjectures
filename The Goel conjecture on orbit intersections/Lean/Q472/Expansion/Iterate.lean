import Mathlib

/-!
# Finite binomial expansion of a primary orbit

Section 3 applies this identity to one primary component at a time.
The nilpotence assumption concerns only the starting vector. The formula
also holds for a zero eigenvalue and for indices shorter than the chain.
-/

namespace Q472.Expansion.Iterate

theorem pow_apply_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A T : Module.End ℂ V) (a : ℂ) (x : V) (d n : ℕ)
    (hA : A = a • (1 : Module.End ℂ V) + T) (hnext : (T ^ (d + 1)) x = 0) :
    (A ^ n) x = ∑ i : Fin (d + 1),
      ((n.choose i.val : ℂ) * a ^ (n - i.val)) • (T ^ i.val) x := by
  have hcomm : Commute T (a • (1 : Module.End ℂ V)) := by
    show T * (a • (1 : Module.End ℂ V)) = (a • (1 : Module.End ℂ V)) * T
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hcast (m : ℕ) : (m : Module.End ℂ V) = (m : ℂ) • (1 : Module.End ℂ V) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  have eval_sum (f : ℕ → Module.End ℂ V) :
      (∑ i ∈ Finset.range (n + 1), f i) x = ∑ i ∈ Finset.range (n + 1), f i x := by
    let eval : Module.End ℂ V →+ V :=
      { toFun := fun g => g x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sum eval f (Finset.range (n + 1))
  calc
    (A ^ n) x = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℂ) * a ^ (n - i)) • (T ^ i) x := by
      rw [hA, add_comm _ T, hcomm.add_pow n, eval_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hcast (n.choose i), mul_smul_comm, mul_one, smul_pow, one_pow,
        mul_smul_comm, mul_one, LinearMap.smul_apply, LinearMap.smul_apply, mul_smul]
    _ = ∑ i ∈ Finset.range (d + 1),
        ((n.choose i : ℂ) * a ^ (n - i)) • (T ^ i) x := by
      rcases le_total n d with h | h
      · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_
        intro i _ hi
        rw [Finset.mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (show n < i by omega), Nat.cast_zero, zero_mul, zero_smul]
      · symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_
        intro i _ hi
        rw [Finset.mem_range] at hi
        have hzero : (T ^ i) x = 0 := by
          have he : i = (i - (d + 1)) + (d + 1) := by omega
          rw [he, pow_add, Module.End.mul_apply, hnext, map_zero]
        rw [hzero, smul_zero]
    _ = _ := Finset.sum_range (fun i : ℕ =>
      ((n.choose i : ℂ) * a ^ (n - i)) • (T ^ i) x)

end Q472.Expansion.Iterate
