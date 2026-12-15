import Mathlib

namespace Q478.Arith

variable {ι K : Type*} [Field K]

def wordEval (x : ι → K) (p : List (List ι × K)) : K :=
  (p.map fun t => t.2 * (t.1.map x).prod).sum

def padTerms (i : ι) (D : ℕ) (p : List (List ι × K)) : List (List ι × K) :=
  p.map fun t => (t.1 ++ List.replicate (D - t.1.length) i, t.2)

theorem padTerms_degree (i : ι) (D : ℕ) (p : List (List ι × K))
    (hp : ∀ t ∈ p, t.1.length ≤ D) :
    ∀ t ∈ padTerms i D p, t.1.length = D := by
  intro t ht
  unfold padTerms at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  simp [Nat.add_sub_of_le (hp s hs)]

theorem word_chart_prod (x : ι → K) (i : ι) (hi : x i ≠ 0) (w : List ι) :
    (w.map x).prod = x i ^ w.length * (w.map fun j => x j / x i).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [ih]
    field_simp
    <;> ring

theorem padTerms_eval (x : ι → K) (i : ι) (hi : x i ≠ 0)
    (D : ℕ) (p : List (List ι × K)) (hp : ∀ t ∈ p, t.1.length ≤ D) :
    wordEval x (padTerms i D p) =
      x i ^ D * wordEval (fun j => x j / x i) p := by
  induction p with
  | nil => simp [wordEval, padTerms]
  | cons t p ih =>
    have ht := hp t (by simp)
    have htail := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))
    simp only [wordEval, padTerms, List.map_cons, List.sum_cons, mul_add] at htail ⊢
    rw [htail]
    congr 1
    simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    rw [word_chart_prod x i hi t.1]
    calc
      _ = (x i ^ t.1.length * x i ^ (D - t.1.length)) *
          (t.2 * (t.1.map fun j => x j / x i).prod) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le ht]

theorem padTerms_ne_zero (x : ι → K) (i : ι) (hi : x i ≠ 0)
    (D : ℕ) (p : List (List ι × K)) (hp : ∀ t ∈ p, t.1.length ≤ D) :
    wordEval x (padTerms i D p) ≠ 0 ↔ wordEval (fun j => x j / x i) p ≠ 0 := by
  rw [padTerms_eval x i hi D p hp]
  simp [hi, pow_ne_zero D hi]

/-- An extra copy of the chart coordinate includes the entire chart complement,
even for a polynomial of degree zero. -/
theorem chart_closed_zero_set (i : ι) (D : ℕ) (p : List (List ι × K))
    (hp : ∀ t ∈ p, t.1.length ≤ D) :
    {x : ι → K | x i * wordEval x (padTerms i D p) = 0} =
      {x : ι → K | x i = 0} ∪
      {x : ι → K | x i ≠ 0 ∧ wordEval (fun j => x j / x i) p = 0} := by
  ext x
  by_cases hi : x i = 0
  · simp [hi]
  · simp [hi, padTerms_eval x i hi D p hp, pow_ne_zero D hi]

theorem chart_closed_code (i : ι) (D : ℕ) (p : List (List ι × K))
    (hp : ∀ t ∈ p, t.1.length ≤ D) :
    let q := (padTerms i D p).map fun t => (i :: t.1, t.2)
    (∀ t ∈ q, t.1.length = D + 1) ∧
    {x : ι → K | wordEval x q = 0} =
      {x : ι → K | x i = 0} ∪
      {x : ι → K | x i ≠ 0 ∧ wordEval (fun j => x j / x i) p = 0} := by
  dsimp only
  constructor
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact congrArg Nat.succ (padTerms_degree i D p hp s hs)
  · rw [← chart_closed_zero_set i D p hp]
    have h (x : ι → K) (l : List (List ι × K)) :
        wordEval x (l.map fun t => (i :: t.1, t.2)) = x i * wordEval x l := by
      induction l with
      | nil => simp [wordEval]
      | cons t l ih =>
        simp only [wordEval, List.map_cons, List.sum_cons, List.prod_cons, mul_add] at ih ⊢
        rw [ih]
        ring
    ext x
    simp only [Set.mem_setOf_eq, h]

end Q478.Arith
