import Mathlib

/-!
The three signed summands in the scalar trace equation have no nonempty
proper zero subsum.  This argument works in the number field itself and
requires no choice of real embedding.
-/

namespace Q472.Sharpness.Subsum

variable {K : Type*} [Field K]

def NoProperZero (a b c : K) : Prop :=
  ∀ s : Finset (Fin 3), s.Nonempty → s ⊂ Finset.univ →
    (∑ i ∈ s, ![a, b, c] i) ≠ 0

private theorem proper_subsets :
    ∀ s : Finset (Fin 3), s.Nonempty → s ⊂ Finset.univ →
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
  decide

theorem noProperZero_of_sum_zero (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : a + b + c = 0) : NoProperZero a b c := by
  have hab : a + b ≠ 0 := by
    intro h
    apply hc
    simpa only [h, zero_add] using he
  have hac : a + c ≠ 0 := by
    intro h
    apply hb
    rw [add_right_comm, h, zero_add] at he
    exact he
  have hbc : b + c ≠ 0 := by
    intro h
    apply ha
    rw [add_assoc, h, add_zero] at he
    exact he
  have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  intro s hs hproper
  rcases proper_subsets s hs hproper with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Finset.sum_singleton]
    exact ha
  · rw [Finset.sum_singleton]
    exact hb
  · rw [Finset.sum_singleton]
    exact hc
  · rw [Finset.sum_insert h01, Finset.sum_singleton]
    exact hab
  · rw [Finset.sum_insert h02, Finset.sum_singleton]
    exact hac
  · rw [Finset.sum_insert h12, Finset.sum_singleton]
    exact hbc

theorem noProperZero_of_solution [CharZero K] (u : K) (hu : u ≠ 0) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m)
    (he : (n : K) * 1 ^ n = (m : K) * u ^ m + (m : K) * (u⁻¹) ^ m) :
    NoProperZero ((n : K) * 1 ^ n) (-((m : K) * u ^ m)) (-((m : K) * (u⁻¹) ^ m)) := by
  have hmn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  apply noProperZero_of_sum_zero
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero n one_ne_zero)
  · exact neg_ne_zero.mpr (mul_ne_zero hmn (pow_ne_zero m hu))
  · exact neg_ne_zero.mpr (mul_ne_zero hmn (pow_ne_zero m (inv_ne_zero hu)))
  · rw [he]
    ring

end Q472.Sharpness.Subsum
