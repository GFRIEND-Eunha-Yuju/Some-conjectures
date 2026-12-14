module

public import Q472Search.Height
public import Q472Search.Sublist
public import Q472Search.Minor
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuotationTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCriterion
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTransfer
public import OAI.NumberTheory.Vojta.Statements

@[expose] public section
noncomputable section

namespace Q472Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

structure Context where
  F : Type
  [field : Field F]
  [nf : NumberField F]
  xs : List F

attribute [instance] Context.field Context.nf

abbrev fieldSort : Fam Context :=
  ⟨tag% "Q472.fieldSort", Context.F, fun _ => inferInstance⟩

/-- A counterexample to the proposed constant on the normalized affine chart. -/
def Bad (c : Context) (i : ℕ × ℕ) (n : ℕ) : Prop :=
  c.xs.length = i.1 ∧
  Module.finrank ℚ c.F ≤ i.2 ∧
  c.xs.sum = -1 ∧
  (∀ ys : List c.F, ys.Sublist c.xs → ys ≠ [] → ys.sum ≠ 0) ∧
  (n : ℝ) * (1 + Real.log |(NumberField.discr c.F : ℝ)| / Module.finrank ℚ c.F +
    totalHit c.xs) < totalHeight c.xs

def iXs (M : ManySortedModel Context) : M.ty fieldSort.list :=
  M.fn fieldSort.list (tag% "Q472.xs") Context.xs

def iBad (M : ManySortedModel Context) (i : M.ty (.quote (ℕ × ℕ)))
    (n : M.N) : Prop :=
  M.fn (.quote (ℕ × ℕ) ⟶ₛ .quote ℕ ⟶ₛ .prop) (tag% "Shadow.Bad") Bad i n

def Violation (M : ManySortedModel Context) (m d : M.N) (r : M.R) : Prop :=
  M.llength (iXs M) = m ∧
  M.degree fieldSort ≤ d ∧
  M.lsum (iXs M) = -1 ∧
  iNondegenerate M fieldSort (iXs M) ∧
  r * (1 + M.disc fieldSort + iTotalHit M fieldSort (iXs M)) <
    iTotalHeight M fieldSort (iXs M)

def unfoldBad : Event fun M : ManySortedModel Context =>
    ∀ m d n : M.N, iBad M (M.pair m d) n ↔ Violation M m d (M.ofNat n) := by
  transfer
  intros
  exact Iff.rfl

def Violations (M : ManySortedModel Context) : Prop :=
  ∀ [M.Basic] (i : ℕ × ℕ) (n : ℕ),
    M.test Bad i n ↔ Violation M i.1 i.2 n

def violations : Event Violations := by
  event_upwards [unfoldBad, quote_prod ℕ ℕ, quote_nat] with M h hp hn
  rintro _ ⟨m, d⟩ n
  change iBad M (M.quote (m, d)) (M.quote n) ↔ Violation M m d n
  rw [hp, hn, hn, hn, h, ofNat_natCast]

/-- A single shared external list witnesses all failures in a model. -/
def Realization (M : ManySortedModel Context) : Prop :=
  ∀ [M.Basic] [M.NumberFieldTheory fieldSort] (i : ℕ × ℕ) (n : ℕ),
    M.test Bad i n →
    ∃ xs : List (M.ty fieldSort),
      M.degree fieldSort ≤ i.2 ∧ xs.sum = -1 ∧
      (∀ ys : List (M.ty fieldSort), ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0) ∧
      ∀ k : ℕ, M.test Bad i k ↔
        (k : M.R) * (1 + M.disc fieldSort +
          (xs.map fun x => M.mean (K := fieldSort) (M.hit (K := fieldSort) x)).sum) <
            (xs.map (M.height (K := fieldSort))).sum

def realization : Event Realization := by
  event_upwards [violations, exists_list fieldSort, sum_list fieldSort,
    nondegenerate fieldSort, totals fieldSort] with M hv hex hsum hnd htot
  intro _ _ i n hn
  obtain ⟨hlen, hd, hs, hnon, _⟩ := (hv i n).mp hn
  obtain ⟨xs, _, he⟩ := hex i.1 (iXs M) hlen
  refine ⟨xs, hd, ?_, ?_, ?_⟩
  · rw [← hsum, he]
    exact hs
  · apply hnd xs
    rw [he]
    exact hnon
  · intro k
    rw [hv i k]
    obtain ⟨hheight, hhit⟩ := htot xs
    rw [he] at hheight hhit
    unfold Violation
    rw [hheight, hhit]
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨hlen, hd, hs, hnon, h⟩⟩

theorem directed (M : ManySortedModel Context) [M.Basic]
    [M.NumberFieldTheory fieldSort] (hr : Realization M)
    (i : ℕ × ℕ) (a b : ℕ) (hab : a ≤ b) (hb : M.test Bad i b) :
    M.test Bad i a := by
  obtain ⟨xs, _, _, _, hf⟩ := hr i b hb
  exact (hf a).mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (factor_nonneg M fieldSort xs))
    ((hf b).mp hb))

end Q472Search
