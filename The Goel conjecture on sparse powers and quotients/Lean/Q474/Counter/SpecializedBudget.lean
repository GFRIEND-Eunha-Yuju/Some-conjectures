import Q474.Counter.CodedHeight

/-! The cost of specializing the polynomial coefficients at time m.
The input list may omit zero coefficients. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Decision Q474.Decision.FieldCode
open scoped Classical

namespace Q474.Counter
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem specialization_height (P : Polynomial K) (H d : ℕ) (hd : P.natDegree ≤ d)
    (hc : ∀ j : ℕ, height (P.coeff j) ≤ H) (m : ℕ) (hm : 0 < m) :
    height (P.eval (m : K)) ≤ (d + 1 : ℝ) * ((H : ℝ) + 1 + d * Real.log m) := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  have ht : (P.natDegree + 1 : ℝ) ≤ d + 1 := by exact_mod_cast Nat.succ_le_succ hd
  have hterm (j : ℕ) (hj : j ∈ Finset.range (P.natDegree + 1)) :
      height (P.coeff j * (m : K) ^ j) ≤ (H : ℝ) + d * Real.log m := by
    have hjd := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hd
    refine (height_mul_le _ _).trans (add_le_add (hc _) ?_)
    rw [height_pow, time_height m hm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjd) hl
  rw [Polynomial.eval_eq_sum_range]
  refine (height_sum_le _ _).trans ?_
  have h := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  have hm' := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (H : ℝ) + d * Real.log m by positivity)
  linarith only [h, hm', ht, Real.log_le_sub_one_of_pos
    (show 0 < (P.natDegree : ℝ) + 1 by positivity)]

def specializationBudgets (d N H : ℕ) : ℕ × ℕ :=
  (N * (d + 1) * d, N * (1 + (d + 1) * (H + 1)))

theorem specializationBudgets_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => specializationBudgets z.1 z.2.1 z.2.2) := by
  have h : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun z : ℕ × ℕ × ℕ => z.1 + 1) := Primrec.succ.comp Primrec.fst
  have hh : Primrec (fun z : ℕ × ℕ × ℕ => z.2.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp h hd) Primrec.fst).pair
    (Primrec.nat_mul.comp h (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hd hh)))

noncomputable def specializationCosts (u : (List Rational.Code × List FieldCode.Code) × ℕ) :
    Part (ℕ × ℕ) :=
  (familyData u.1).map fun dy => specializationBudgets u.2 u.1.2.length (dy.1 * dy.2)

theorem specializationCosts_partrec : Partrec specializationCosts := by
  have hm : Primrec (fun z : ((List Rational.Code × List FieldCode.Code) × ℕ) × ℕ × ℕ =>
      specializationBudgets z.1.2 z.1.1.2.length (z.2.1 * z.2.2)) :=
    specializationBudgets_primrec.comp ((Primrec.snd.comp Primrec.fst).pair
      ((Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
  exact (familyData_partrec.comp Computable.fst).map (Computable₂.mk hm.to_comp)

variable {σ : Fin n → Type} [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]

theorem specialization_budget (P : ∀ i, σ i → Polynomial K) (N H d : ℕ)
    (hN : ∑ i, Fintype.card (σ i) ≤ N)
    (hd : ∀ i j, (P i j).natDegree ≤ d) (hc : ∀ i j k, height ((P i j).coeff k) ≤ H)
    (m : ℕ) (hm : 0 < m) :
    (∑ i, localCost (coeffError (fun j => (P i j).eval (m : K)))) ≤
      ((specializationBudgets d N H).1 : ℝ) * Real.log m +
        ((specializationBudgets d N H).2 : ℝ) := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  let C := (d + 1 : ℝ) * ((H : ℝ) + 1 + d * Real.log m)
  have h (i : Fin n) :
      localCost (coeffError (fun j => (P i j).eval (m : K))) ≤
        (Fintype.card (σ i) : ℝ) * (1 + C) := by
    rw [coeffError_cost]
    have ht := (affineHeight_le_sum _).trans (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => specialization_height (P i j) H d (hd i j) (hc i j) m hm))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
    have hpos : 0 < (Fintype.card (σ i) : ℝ) := by exact_mod_cast Fintype.card_pos
    unfold C
    linarith only [ht, Real.log_le_sub_one_of_pos hpos]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN)
    (show 0 ≤ 1 + C by unfold C; positivity)).trans_eq ?_
  unfold C specializationBudgets
  push_cast
  ring

theorem specializationCosts_correct {a : K} {rel : List Rational.Code}
    {ps : List FieldCode.Code} {xs : List K}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hx : List.Forall₂ (Represents a) ps xs)
    (P : ∀ i, σ i → Polynomial K) (d : ℕ) (hd : ∀ i j, (P i j).natDegree ≤ d)
    (hc : ∀ i j k, (P i j).coeff k ≠ 0 → (P i j).coeff k ∈ xs)
    (hN : ∑ i, Fintype.card (σ i) ≤ xs.length) :
    ∃ AB, specializationCosts ((rel,ps),d) = Part.some AB ∧
      ∀ m : ℕ, 0 < m → (∑ i, localCost (coeffError (fun j => (P i j).eval (m : K)))) ≤
        (AB.1 : ℝ) * Real.log m + (AB.2 : ℝ) := by
  obtain ⟨dy,he,hD,hY,hi,hb⟩ := familyData_correct hgen ha hr hx
  refine ⟨specializationBudgets d xs.length (dy.1 * dy.2), ?_,
    specialization_budget P _ _ d hN hd ?_⟩
  · simp only [specializationCosts, he, Part.map_some, hx.length_eq]
  · intro i j k
    by_cases hz : (P i j).coeff k = 0
    · rw [hz, height_zero]
      exact Nat.cast_nonneg _
    exact height_of_family_data hD hY _ (hi _ (hc i j k hz)) (hb _ (hc i j k hz))

end Q474.Counter
