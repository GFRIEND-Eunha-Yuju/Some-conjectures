import Mathlib

/-!
Two algebraic steps of §2. The geometric argument supplies an additive
operator acting diagonally on the coordinate functions. The local calculation
takes the orders of the two factors of a Segre point, with minima attained.
-/

namespace Q472.Height.Contact

open Finset

section Weights

variable {ι K : Type*} [Field K] {s : Finset ι} {w z : ι → K}

private theorem annihilator_sum_eq_zero
    (hm : ∀ n : ℕ, (∑ i ∈ s, w i ^ n * z i) = 0)
    (b : Finset K) (n : ℕ) :
    (∑ i ∈ s, (∏ a ∈ b, (w i - a)) * (w i ^ n * z i)) = 0 := by
  classical
  induction b using Finset.induction_on generalizing n with
  | empty => simpa using hm n
  | @insert a b ha ih =>
    calc
      _ = (∑ i ∈ s, (∏ u ∈ b, (w i - u)) * (w i ^ (n+1) * z i)) -
          a * (∑ i ∈ s, (∏ u ∈ b, (w i - u)) * (w i ^ n * z i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.prod_insert ha, pow_succ]
        ring
      _ = 0 := by rw [ih (n+1), ih n, mul_zero, sub_zero]

/-- Multiplying by the product of the linear factors for the other weights
isolates the whole class of a weight, including repeated occurrences. -/
theorem weight_class_sum_eq_zero [DecidableEq K]
    (hm : ∀ n : ℕ, (∑ i ∈ s, w i ^ n * z i) = 0) (a : K) :
    (∑ i ∈ s.filter (fun i => w i = a), z i) = 0 := by
  let b := (s.image w).erase a
  have hn : (∏ u ∈ b, (a - u)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro u hu
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hu).1)
  apply mul_left_cancel₀ hn
  rw [mul_zero, Finset.mul_sum, Finset.sum_filter]
  refine Eq.trans ?_ (annihilator_sum_eq_zero hm b 0)
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases h : w i = a
  · simp [h]
  · have hmem : w i ∈ b := Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem w hi⟩
    have hp : (∏ u ∈ b, (w i - u)) = 0 :=
      Finset.prod_eq_zero hmem (sub_self (w i))
    simp [h, hp]

theorem weights_eq_of_nondegenerate
    (hm : ∀ n : ℕ, (∑ i ∈ s, w i ^ n * z i) = 0)
    (hnd : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, z i) = 0 → t = s)
    (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
    w i = w j := by
  classical
  have he : s.filter (fun k => w k = w j) = s :=
    hnd _ (Finset.filter_subset _ _) ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      (weight_class_sum_eq_zero hm (w j))
  have hi' : i ∈ s.filter (fun k => w k = w j) := by rwa [he]
  exact (Finset.mem_filter.mp hi').2

/-- Iterating the operator on the initial zero relation produces the moments.
The integer-weight hypothesis makes additivity alone sufficient. -/
theorem moments_of_additive_operator (D : K →+ K) (u : ι → ℤ)
    (hD : ∀ i ∈ s, D (z i) = (u i : K) * z i)
    (hz : (∑ i ∈ s, z i) = 0) (n : ℕ) :
    (∑ i ∈ s, (u i : K) ^ n * z i) = 0 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    calc
      _ = D (∑ i ∈ s, (u i : K) ^ n * z i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hd : D ((u i : K) ^ n * z i) = (u i : K) ^ n * D (z i) := by
          rw [← Int.cast_pow, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
        rw [hd, hD i hi, pow_succ, mul_assoc]
      _ = 0 := by rw [ih, map_zero]

theorem integer_weights_eq [CharZero K] (D : K →+ K) (u : ι → ℤ)
    (hD : ∀ i ∈ s, D (z i) = (u i : K) * z i)
    (hz : (∑ i ∈ s, z i) = 0)
    (hnd : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, z i) = 0 → t = s)
    (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
    u i = u j := by
  have he : (u i : K) = (u j : K) :=
    weights_eq_of_nondegenerate (w := fun k => (u k : K))
      (moments_of_additive_operator D u hD hz) hnd i hi j hj
  exact_mod_cast he

end Weights

/-- The order of a row product after primitive normalization is the sum
of the entry orders minus the common minimum once per entry. -/
theorem segre_contact_iff {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (r : ι → ℤ) (c : κ → ℤ) (j₀ : ι) (i₀ : κ)
    (hj₀ : j₀ ∈ rows) (hi₀ : i₀ ∈ cols)
    (hr : ∀ j ∈ rows, r j₀ ≤ r j) (hc : ∀ i ∈ cols, c i₀ ≤ c i) :
    (∀ j ∈ rows, 0 < ∑ i ∈ cols, (r j + c i - (r j₀ + c i₀))) ↔
      ∃ i ∈ cols, ∃ k ∈ cols, c i ≠ c k := by
  constructor
  · intro h
    by_contra! hall
    have hz : (∑ i ∈ cols, (r j₀ + c i - (r j₀ + c i₀))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hall i hi i₀ hi₀, sub_self]
    exact (ne_of_gt (h j₀ hj₀)) hz
  · rintro ⟨i, hi, k, hk, hne⟩ j hj
    have hrow := hr j hj
    refine Finset.sum_pos' ?_ ?_
    · intro l hl
      have := hc l hl
      omega
    · have hi' := hc i hi
      have hk' := hc k hk
      by_cases he : c i = c i₀
      · exact ⟨k, hk, by omega⟩
      · exact ⟨i, hi, by omega⟩

end Q472.Height.Contact
