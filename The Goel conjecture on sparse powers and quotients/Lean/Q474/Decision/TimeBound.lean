import Q474.Decision.RelationData
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

namespace Q474.Decision.FieldCode
open NumberField
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem time_denominator {m D : ℕ} (hm : 0 < m) (hd : 0 < D)
    (h : IsIntegral ℤ ((D : K) / m)) : m ≤ D := by
  by_contra! he
  let x : 𝓞 K := ⟨_,h⟩
  have hx : x ≠ 0 := by
    apply (Subalgebra.coe_eq_zero _).not.mp
    exact div_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr hm.ne')
  have ht (w : InfinitePlace K) : w (x : K) < 1 := by
    change w ((D : K) / m) < 1
    rw [map_div₀, InfinitePlace.map_natCast, InfinitePlace.map_natCast,
      div_lt_one (by exact_mod_cast hm : (0 : ℝ) < m)]
    exact_mod_cast he
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (ht w).not_ge (InfinitePlace.one_le_of_lt_one hx fun {_} _ => ht _)

set_option maxHeartbeats 900000 in
theorem time_bound {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (c : ι → K) (hc : ∀ i ∈ s, c i ≠ 0) (a : ι → ℤ) (ha : Set.InjOn a (s : Set ι))
    {D : ℕ} (hd : 0 < D) (hi : ∀ i ∈ s, ∀ j ∈ s, IsIntegral ℤ ((D : K) * (c j / c i)))
    (m : ℕ) (hm : 0 < m) (he : (∑ j ∈ s, c j * (m : K) ^ a j) = 0) :
    m ≤ D := by
  classical
  obtain ⟨i,hmem,hmin⟩ := s.exists_min_image a hne
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let F := fun j => (D : K) * (c j / c i) * (m : K) ^ (a j - a i - 1)
  have hf : (∑ j ∈ s, F j) = 0 := by
    have h := congrArg (fun z : K => ((D : K) / c i * (m : K) ^ (-a i - 1)) * z) he
    simp only [Finset.mul_sum, mul_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [F]
    rw [show a j - a i - 1 = a j + (-a i - 1) by omega, zpow_add₀ hm', div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  rw [← Finset.add_sum_erase _ _ hmem] at hf
  have heq : F i = (D : K) / m := by
    dsimp [F]
    rw [div_self (hc _ hmem), mul_one, sub_self, zero_sub, zpow_neg, zpow_one, div_eq_mul_inv]
  rw [heq] at hf
  apply time_denominator hm hd (K := K)
  rw [eq_neg_of_add_eq_zero_left hf]
  apply IsIntegral.neg
  apply IsIntegral.sum
  intro j hj
  obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
  have hh : a i < a j := lt_of_le_of_ne (hmin _ hj) (fun h => hji (ha hj hmem h.symm))
  dsimp [F]
  apply (hi i hmem j hj).mul
  rw [← Int.toNat_of_nonneg (show 0 ≤ a j - a i - 1 by omega), zpow_natCast]
  exact (isIntegral_natCast (R := ℤ) m).pow _

end Q474.Decision.FieldCode
