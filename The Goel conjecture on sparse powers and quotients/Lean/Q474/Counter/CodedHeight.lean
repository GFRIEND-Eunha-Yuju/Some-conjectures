import Q474.Counter.HeightBudget

/-! Partially recursive bounds for the sum of the root heights and the
sum of coefficient costs. The input is a single list of field codes. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Decision Q474.Decision.FieldCode
open scoped Classical

namespace Q474.Counter

def integerBudgets (N : ℕ) (dy : ℕ × ℕ) : ℕ × ℕ :=
  (N * (dy.1 * dy.2), N * (dy.1 * dy.2 + 1))

theorem integerBudgets_primrec : Primrec₂ integerBudgets := by
  have h : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1 * z.2.2) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk ((Primrec.nat_mul.comp Primrec.fst h).pair
    (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp h)))

noncomputable def familyHeights (u : List Rational.Code × List FieldCode.Code) : Part (ℕ × ℕ) :=
  (familyData u).map (integerBudgets u.2.length)

theorem familyHeights_partrec : Partrec familyHeights := by
  have hm : Primrec (fun z : (List Rational.Code × List FieldCode.Code) × ℕ × ℕ =>
      integerBudgets z.1.2.length z.2) :=
    integerBudgets_primrec.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  exact familyData_partrec.map (Computable₂.mk hm.to_comp)

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Fintype α] {n : ℕ} {σ : Fin n → Type} [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    {a : K} {rel : List Rational.Code} {ps : List FieldCode.Code} {xs : List K}

theorem familyHeights_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hx : List.Forall₂ (Represents a) ps xs)
    (g : α → K) (hg : ∀ j, g j ∈ xs) (hg' : Fintype.card α ≤ xs.length)
    (e : K →+* L) (c : ∀ i, σ i → K) (hc : ∀ i j, c i j ∈ xs)
    (hc' : ∑ i, Fintype.card (σ i) ≤ xs.length) :
    ∃ GR, familyHeights (rel, ps) = Part.some GR ∧
      (∑ i, height (g i)) ≤ (GR.1 : ℝ) ∧
      (∑ i, localCost (coeffError (fun j => e (c i j)))) ≤ (GR.2 : ℝ) := by
  obtain ⟨dy,he,hD,hY,hi,hb⟩ := familyData_correct hgen ha hr hx
  have h (x : K) (hmem : x ∈ xs) :=
    height_of_family_data hD hY x (hi x hmem) (hb x hmem)
  refine ⟨integerBudgets xs.length dy, ?_,
    roots_budget g _ _ (fun i => h _ (hg i)) hg',
    supports_budget e c _ _ (fun i j => h _ (hc i j)) hc'⟩
  simp only [familyHeights, he, Part.map_some, hx.length_eq]

theorem listedHeights_correct {k : ℕ} (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (g : Fin k → K) (e : K →+* L) (c : ∀ i, σ i → K)
    (f : Fin (Fintype.card (Σ i, σ i)) ≃ (Σ i, σ i))
    (hx : List.Forall₂ (Represents a) ps
      (List.ofFn g ++ List.ofFn (fun j => c (f j).1 (f j).2))) :
    ∃ GR, familyHeights (rel, ps) = Part.some GR ∧
      (∑ i, height (g i)) ≤ (GR.1 : ℝ) ∧
      (∑ i, localCost (coeffError (fun j => e (c i j)))) ≤ (GR.2 : ℝ) := by
  refine familyHeights_correct hgen ha hr hx g ?_ ?_ e c ?_ ?_
  · intro i
    exact List.mem_append_left _ ((List.mem_ofFn' _ _).mpr ⟨i,rfl⟩)
  · simp only [Fintype.card_fin, List.length_append, List.length_ofFn]
    exact Nat.le_add_right _ _
  · intro i j
    obtain ⟨k,hk⟩ := f.surjective ⟨i,j⟩
    apply List.mem_append_right
    exact (List.mem_ofFn' _ _).mpr ⟨k, congrArg (fun u : Σ i, σ i => c u.1 u.2) hk⟩
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, Fintype.card_sigma]
    exact Nat.le_add_left _ _

end Q474.Counter
