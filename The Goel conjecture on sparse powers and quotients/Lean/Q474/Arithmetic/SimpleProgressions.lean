import Q474.Arithmetic.SimpleReport
import Q474.Decision.Progressions

/-! Interpret a quotient report as a finite initial set and arithmetic
progressions, and specialize it to ordinary polynomial term lists. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]

theorem simple_degree (G : List (List K × K)) (hs : ∀ z ∈ G, z.1.length ≤ 1) :
    termDegree (decodedTerms G) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (termDegree_upper _ _).mpr
  intro z hz
  obtain ⟨⟨c,b⟩,hc,rfl⟩ := List.mem_map.mp hz
  have h : c.length ≤ 1 := hs _ hc
  change (listPolynomial c).natDegree ≤ 0
  cases c with
  | nil => simp [listPolynomial]
  | cons a c =>
    have he : c = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
    simp [he,listPolynomial]

def readPeriodic (t : PeriodicCode) : PeriodicTable :=
  ⟨t.1,t.2.1,t.2.2.1.toFinset,t.2.2.2.toFinset⟩

theorem readPeriodic_iff (t : PeriodicCode) (n : ℕ) :
    (readPeriodic t).accept n = true ↔ codeMem t n := by
  by_cases h : n < t.1 <;> simp [readPeriodic,PeriodicTable.accept,codeMem,h]

theorem simple_progressions (S : Set (FinPlace K)) (hS : S.Finite)
    (F G : List (K × Polynomial K)) (hs : ∀ z ∈ G, z.2.natDegree = 0) :
    ∃ t : PeriodicTable, 0 < t.period ∧ ∀ n,
      (evalTermList G n ≠ 0 ∧ evalTermList F n / evalTermList G n ∈ S.integer K) ↔
        n ∈ t.initialHits ∨ ∃ r ∈ t.starts, ∃ k : ℕ, n = r + t.period * k := by
  have hg : ∀ z ∈ toSeries G, z.1.length ≤ 1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    simp [coefficients_range,hs x hx]
  obtain ⟨v,hv,he⟩ := simple_exact_table S hS (toSeries F) (toSeries G) (simple_degree _ hg)
  refine ⟨readPeriodic v,hv,fun n => ?_⟩
  rw [← (readPeriodic v).progressions hv n, readPeriodic_iff, he, quotientTruth, toSeries_eval,
      toSeries_eval]

end Q474.Arithmetic.StackField
