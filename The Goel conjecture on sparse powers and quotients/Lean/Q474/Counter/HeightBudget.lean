import Q474.Counter.PolynomialCost
import Q474.Decision.RelationData

/-! Integer height budgets from a common denominator and a uniform bound
on complex embeddings. The same coefficient estimate works over any
number field receiving the coefficients. -/

open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {K L α ι : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Fintype α] [Fintype ι] {n : ℕ}

theorem height_of_family_data {D Y : ℕ} (hD : 0 < D) (hY : 1 ≤ Y)
    (x : K) (hi : IsIntegral ℤ ((D : K) * x))
    (hb : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (Y : ℝ)) :
    height x ≤ ((D * Y : ℕ) : ℝ) := by
  have he : (D : ℝ) * (Y : ℝ) ≤ Real.exp ((D * Y : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  apply affineHeight_le_of_denom (Set.finite_range (fun _ : Unit => x)) (Nat.cast_nonneg _)
    (show (D : K) ≠ 0 from Nat.cast_ne_zero.mpr hD.ne')
  · simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (D : ℤ)))
  · intro σ
    rw [map_natCast, Complex.norm_natCast]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (by exact_mod_cast hY : (1 : ℝ) ≤ Y)).trans he
  · exact fun _ => hi
  · intro σ i
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hb σ) (Nat.cast_nonneg D)).trans he

theorem coeffError_zero_cost :
    localCost (coeffError (0 : ι → K)) = Real.log (Fintype.card ι) := by
  have hinj : Function.Injective (Place.inf : NumberField.InfinitePlace K → Place K) := by
    intro x y h
    simpa using h
  have h (v : NumberField.InfinitePlace K) : coeffError (0 : ι → K) (.inf v) =
      (Place.inf v).weight * Real.log (Fintype.card ι) := by
    have he : (Place.inf v).abvMax (fun o => Option.elim o 1 (0 : ι → K)) = 1 := by
      refine le_antisymm ?_ ((Place.inf v).one_le_abvMax_elim (Set.finite_range _))
      apply Place.abvMax_le _ zero_le_one
      rintro (_|i) <;> simp
    rw [coeffError, coefficientBound, he, mul_one, if_pos (Place.isInf_inf v)]
  unfold localCost
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image Place.inf),
    Finset.sum_image hinj.injOn]
  · simp only [h, ← Finset.sum_mul, Place.sum_weight_inf, one_mul]
  · rintro (v|v) hv
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exfalso
      apply hv
      rw [coeffError, finite_coeffBound (0 : ι → K) v (by simp), Real.log_one, mul_zero]

theorem coeffError_cost [Nonempty ι] (c : ι → K) :
    localCost (coeffError c) = Real.log (Fintype.card ι) + affineHeight c := by
  rw [specialized_cost, coeffError_zero_cost]

theorem roots_budget (g : α → K) (H N : ℕ)
    (hg : ∀ i, height (g i) ≤ H) (hN : Fintype.card α ≤ N) :
    (∑ i, height (g i)) ≤ ((N * H : ℕ) : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hg i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [Nat.cast_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (Nat.cast_nonneg H))

theorem support_budget [Nonempty ι] (e : K →+* L) (c : ι → K) (H : ℕ)
    (hc : ∀ i, height (c i) ≤ H) :
    localCost (coeffError (fun i => e (c i))) ≤ ((Fintype.card ι * (H + 1) : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (affineHeight_le_sum c).trans (roots_budget c H _ hc le_rfl)
  rw [coeffError_cost, affineHeight_map e c]
  push_cast at h ⊢
  linarith only [h, Real.log_le_sub_one_of_pos hn]

theorem supports_budget {σ : Fin n → Type} [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    (e : K →+* L) (c : ∀ i, σ i → K) (H N : ℕ)
    (hc : ∀ i j, height (c i j) ≤ H) (hN : ∑ i, Fintype.card (σ i) ≤ N) :
    (∑ i, localCost (coeffError (fun j => e (c i j)))) ≤ ((N * (H + 1) : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => support_budget e (c i) H (hc i))).trans ?_
  rw [← Nat.cast_sum, ← Finset.sum_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ hN)

end Q474.Counter
