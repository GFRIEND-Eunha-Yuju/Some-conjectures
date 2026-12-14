import Q476.AlgoSparse

/-! Bounding the polynomial height constant by the heights of the nonzero
coefficients. A leading one accounts for the truncation at finite places. -/

namespace Q476.CurveEllipticError

open Q476.Algo Height Height.AdmissibleAbsValues

variable {ι K L : Type*} [Fintype ι] [Field K] [Field L]

def cost [DecidableEq L] (code : L → ℕ) (p : ι → PolyExpr (Fin 3) L) : ℕ :=
  (∑ j, (p j).support.card) + ∑ j, ∑ d ∈ (p j).support, code ((p j).coeff d)

noncomputable def coefficients (p : ι → MvPolynomial (Fin 3) K) :
    Unit ⊕ (Σ j, ↥((p j).support)) → K :=
  Sum.elim (fun _ => 1) (fun jd => (p jd.1).coeff jd.2.val)

variable [Nonempty ι]

private theorem local_max (p : ι → MvPolynomial (Fin 3) K) (v : AbsoluteValue K ℝ) :
    (⨆ j, max (⨆ s : (p j).support, v ((p j).coeff s.val)) 1) =
      ⨆ i, v (coefficients p i) := by
  have one : (1 : ℝ) ≤ ⨆ i, v (coefficients p i) := by
    have h := Finite.le_ciSup (fun i => v (coefficients p i)) (.inl ())
    simpa [coefficients] using h
  apply le_antisymm
  · refine ciSup_le fun j => max_le ?_ one
    exact Real.iSup_le (fun s => Finite.le_ciSup_of_le (.inr ⟨j, s⟩) le_rfl)
      (zero_le_one.trans one)
  · apply ciSup_le
    rintro (u | ⟨j, s⟩)
    · obtain ⟨j⟩ := ‹Nonempty ι›
      change v 1 ≤ _
      rw [map_one]
      exact Finite.le_ciSup_of_le j (le_max_right _ _)
    · exact Finite.le_ciSup_of_le j (le_max_of_le_left (Finite.le_ciSup_of_le s le_rfl))

variable [AdmissibleAbsValues K]

open Multiset in
private theorem mul_bound (p : ι → MvPolynomial (Fin 3) K)
    (A : ℝ) (positive : 1 ≤ A) (size : ∀ j, ((p j).support.card : ℝ) ≤ A) :
    max (mulHeightBound p) 1 ≤ A ^ totalWeight K * mulHeight (coefficients p) := by
  have hn : coefficients p ≠ 0 := fun h => one_ne_zero (congrFun h (.inl ()))
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ positive) (one_le_mulHeight _))
  have arch (v : AbsoluteValue K ℝ) :
      (⨆ j, (AddMonoidAlgebra.coeff (p j)).sum (fun _ c => v c)) ≤
        A * (⨆ i, v (coefficients p i)) := by
    apply ciSup_le
    intro j
    change (∑ d ∈ (p j).support, v ((p j).coeff d)) ≤ _
    calc
      _ ≤ ∑ _d ∈ (p j).support, (⨆ i, v (coefficients p i)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact Finite.le_ciSup_of_le (.inr ⟨j, ⟨d, hd⟩⟩) le_rfl
      _ = ((p j).support.card : ℝ) * (⨆ i, v (coefficients p i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (size j) (Real.iSup_nonneg_of_nonnegHomClass v _)
  simp only [mulHeightBound_eq, local_max p, mulHeight_eq hn]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun v =>
    Real.iSup_nonneg_of_nonnegHomClass v.val _)
  rw [← prod_replicate, totalWeight, ← map_const', ← prod_map_mul]
  refine prod_map_le_prod_map₀ _ _ ?_ (fun v _ => arch v)
  intro v _
  exact Real.iSup_nonneg (fun j => Finsupp.sum_nonneg' fun _ => v.nonneg _)

private theorem log_bound (p : ι → MvPolynomial (Fin 3) K)
    (height : logHeight (coefficients p) ≤ ∑ i, logHeight₁ (coefficients p i)) :
    Real.log (max (mulHeightBound p) 1) ≤
      ((∑ j, (p j).support.card : ℕ) : ℝ) * totalWeight K +
        ∑ j, ∑ d ∈ (p j).support, logHeight₁ ((p j).coeff d) := by
  let A := ((∑ j, (p j).support.card : ℕ) : ℝ) + 1
  have positive : 1 ≤ A := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have size (j : ι) : ((p j).support.card : ℝ) ≤ A := by
    have h : (p j).support.card ≤ ∑ i, (p i).support.card :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (p i).support.card) (Finset.mem_univ j)
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  have pos := zero_lt_one.trans_le positive
  have upper := Real.log_le_log (zero_lt_one.trans_le (le_max_right _ _))
    (mul_bound p A positive size)
  rw [Real.log_mul (pow_ne_zero _ pos.ne') (mulHeight_ne_zero _), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at upper
  refine upper.trans (add_le_add ?_ (height.trans ?_))
  · rw [mul_comm (↑(totalWeight K) : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [A, add_sub_cancel_right] using Real.log_le_sub_one_of_pos pos
  · rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [coefficients, Sum.elim_inl, Sum.elim_inr, logHeight₁_one,
      Finset.sum_const_zero, zero_add]
    exact le_of_eq (Finset.sum_congr rfl fun j _ =>
      Finset.sum_attach (p j).support (fun d => logHeight₁ ((p j).coeff d)))

theorem cost_bound [DecidableEq L] (code : L → ℕ) (f : K →+* L)
    (estimate : ∀ x, logHeight₁ x ≤ (code (f x) : ℝ) * totalWeight K)
    (p : ι → MvPolynomial (Fin 3) K) (P : ι → PolyExpr (Fin 3) L)
    (eq : ∀ j, (P j).toMv = MvPolynomial.map f (p j))
    (height : logHeight (coefficients p) ≤ ∑ i, logHeight₁ (coefficients p i)) :
    Real.log (max (mulHeightBound p) 1) ≤ (cost code P : ℝ) * totalWeight K := by
  have support (j : ι) : (P j).support = (p j).support := by
    rw [PolyExpr.support_eq, eq]
    ext d
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, MvPolynomial.mem_support_iff]
    exact not_congr (map_eq_zero_iff f f.injective)
  have coeff (j : ι) (d : Fin 3 →₀ ℕ) : (P j).coeff d = f ((p j).coeff d) := by
    rw [PolyExpr.coeff_eq, eq, MvPolynomial.coeff_map]
  refine (log_bound p height).trans ?_
  simp only [cost, support, coeff, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun d _ => estimate ((p j).coeff d))

end Q476.CurveEllipticError
