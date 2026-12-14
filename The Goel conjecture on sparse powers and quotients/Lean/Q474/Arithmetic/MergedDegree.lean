import Q474.Arithmetic.TrialData

/-! The merged coefficient degree is bounded by that of the original
list. On the problem's nonzero input bases merging preserves index zero. -/
namespace Q474.Arithmetic
open Q474.Decision Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem termDegree_upper (F : List (K × Polynomial K)) (d : ℕ) :
    termDegree F ≤ d ↔ ∀ z ∈ F, z.2.natDegree ≤ d := by
  constructor
  · exact fun h z hz => (termDegree_le F z hz).trans h
  · induction F with
    | nil => exact fun _ => Nat.zero_le _
    | cons z F ih =>
      intro h
      rw [List.forall_mem_cons] at h
      exact max_le h.1 (ih h.2)

theorem insertTerm_degree (z : K × Polynomial K) (F : List (K × Polynomial K))
    (d : ℕ) (hz : z.2.natDegree ≤ d) (hF : termDegree F ≤ d) :
    termDegree (insertTerm z F) ≤ d := by
  induction F with
  | nil => exact max_le hz (Nat.zero_le _)
  | cons t F ih =>
    change max t.2.natDegree (termDegree F) ≤ d at hF
    obtain ⟨ht,hF⟩ := max_le_iff.mp hF
    rw [insertTerm]
    split
    · exact max_le ((natDegree_add_le _ _).trans (max_le hz ht)) hF
    · exact max_le ht (ih hF)

theorem progressionTerm_degree (z : K × Polynomial K) (w r : ℕ) :
    (progressionTerm z w r).2.natDegree ≤ z.2.natDegree := by
  have hc : (C (w : K) * X + C (r : K)).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_mul_le).trans ?_) ?_ <;> simp
  change (C _ * z.2.comp _).natDegree ≤ _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add, natDegree_comp]
  exact (Nat.mul_le_mul_left _ hc).trans (Nat.mul_one _).le

theorem mergeProgression_degree (F : List (K × Polynomial K)) (w r : ℕ) :
    termDegree (mergeProgression F w r) ≤ termDegree F := by
  induction F with
  | nil => exact le_rfl
  | cons z F ih =>
    rw [mergeProgression_cons]
    exact insertTerm_degree _ _ _ ((progressionTerm_degree z w r).trans (le_max_left _ _))
      (ih.trans (le_max_right _ _))

theorem mergeProgression_ne (F : List (K × Polynomial K)) (w r : ℕ)
    (h : ∀ z ∈ F, z.1 ≠ 0) : ∀ z ∈ mergeProgression F w r, z.1 ≠ 0 := by
  intro z hz
  obtain ⟨x,hx,he⟩ := (mergeProgression_root_iff F w r z.1).mp
    (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [he]
  exact pow_ne_zero _ (h _ hx)

theorem reducedTerms_all (F : List (K × Polynomial K)) (h : ∀ z ∈ F, z.1 ≠ 0) (m : ℕ) :
    evalTermList (reducedTerms F) m = evalTermList F m := by
  classical
  have aux (l : List (K × Polynomial K)) (hl : ∀ z ∈ l, z.1 ≠ 0) :
      evalTermList (l.filter fun z => decide (z.1 ≠ 0 ∧ z.2 ≠ 0)) m = evalTermList l m := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.filter_cons]
      by_cases hp : z.2 = 0
      · simp only [hp, ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, ih hl.2, evalTermList_cons, Polynomial.eval_zero, zero_mul, zero_add]
      rw [ite_eq_left (decide_eq_true ⟨hl.1,hp⟩), evalTermList_cons, evalTermList_cons z l, ih hl.2]
  rw [reducedTerms, aux _ (mergeProgression_ne _ _ _ h), mergeProgression_eval, one_mul, add_zero]

variable [NumberField K]

theorem cleared_degree (F : List (K × Polynomial K)) (d r : ℕ) :
    termDegree (clearedTerms F d r) ≤ termDegree F := by
  apply (termDegree_upper _ _).mpr
  intro z hz
  refine (termDegree_le _ _ (List.mem_filter.mp hz).1).trans ?_
  exact (mergeProgression_degree _ 1 0).trans (mergeProgression_degree F _ r)

theorem cleared_all (F : List (K × Polynomial K)) (h : ∀ z ∈ F, z.1 ≠ 0) (d r m : ℕ) :
    evalTermList (clearedTerms F d r) m =
      evalTermList F (torsionStep (Module.finrank ℚ K) d * m + r) := by
  rw [clearedTerms, reducedTerms_all _ (mergeProgression_ne _ _ _ h), mergeProgression_eval]

end
end Q474.Arithmetic
