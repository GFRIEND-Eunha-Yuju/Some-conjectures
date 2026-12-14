import Q476.AlgoAbsoluteRelation

/-!
Search for the first degree of a monic integral relation. The coefficients
are tried in order of increasing absolute value. Horner evaluation shares
the product for all extensions of a given high-degree prefix.
-/

namespace Q476.Algo.Absolute

open Polynomial CurveAffineExact

private def scanMagnitudes (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | start, count + 1 =>
      if test start then true else scanMagnitudes test (start + 1) count

private theorem scanMagnitudes_iff (test : ℕ → Bool) (start count : ℕ) :
    scanMagnitudes test start count = true ↔
      ∃ i, start ≤ i ∧ i < start + count ∧ test i = true := by
  induction count generalizing start with
  | zero =>
    constructor
    · simp [scanMagnitudes]
    · rintro ⟨i, lo, hi, _⟩
      omega
  | succ count ih =>
    rw [scanMagnitudes]
    by_cases hit : test start = true
    · exact iff_of_true (by rw [if_pos hit]) ⟨start, le_rfl, by omega, hit⟩
    rw [if_neg hit, ih]
    constructor
    · rintro ⟨i, lo, hi, valid⟩
      exact ⟨i, by omega, by omega, valid⟩
    · rintro ⟨i, lo, hi, valid⟩
      have ne : i ≠ start := fun h => hit (h ▸ valid)
      exact ⟨i, by omega, by omega, valid⟩

private def boundedCoeff (B : ℕ) (test : ℤ → Bool) : Bool :=
  test 0 || scanMagnitudes
    (fun i => test (.ofNat (i + 1)) || test (.negSucc i)) 0 B

private theorem boundedCoeff_iff (B : ℕ) (test : ℤ → Bool) :
    boundedCoeff B test = true ↔ ∃ a : ℤ, a.natAbs ≤ B ∧ test a = true := by
  rw [boundedCoeff, Bool.or_eq_true, scanMagnitudes_iff, zero_add]
  simp only [Bool.or_eq_true]
  constructor
  · rintro (hit | ⟨i, _, hi, hit⟩)
    · exact ⟨0, Nat.zero_le _, hit⟩
    rcases hit with pos | neg
    · exact ⟨.ofNat (i + 1), hi, pos⟩
    · exact ⟨.negSucc i, hi, neg⟩
  · rintro ⟨a, ha, hit⟩
    cases a with
    | ofNat n =>
      cases n with
      | zero => exact .inl hit
      | succ i => exact .inr ⟨i, Nat.zero_le _, ha, .inl hit⟩
    | negSucc i => exact .inr ⟨i, Nat.zero_le _, ha, .inr hit⟩

variable {L : Type*} [Field L]

private def wordTest (y : L) (B : ℕ) : ℕ → (L → Bool) → Bool
  | 0, test => test 1
  | n + 1, test => wordTest y B n fun value =>
      let product := y * value
      boundedCoeff B fun a => test ((a : L) + product)

private theorem wordTest_iff (y : L) (B n : ℕ) (test : L → Bool) :
    wordTest y B n test = true ↔
      ∃ c : List ℤ, c.length = n ∧ (∀ a ∈ c, a.natAbs ≤ B) ∧
        test (evalWord y c) = true := by
  induction n generalizing test with
  | zero => simp [wordTest]
  | succ n ih =>
    rw [wordTest, ih]
    constructor
    · rintro ⟨c, length, bound, hit⟩
      obtain ⟨a, ha, valid⟩ := (boundedCoeff_iff B
        (fun a => test ((a : L) + y * evalWord y c))).mp hit
      refine ⟨a :: c, by simp [length], ?_, valid⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact ha
      · exact bound b mem
    · rintro ⟨c, length, bound, hit⟩
      cases c with
      | nil => simp at length
      | cons a c =>
        refine ⟨c, Nat.succ.inj length, fun b hb => bound b (List.mem_cons_of_mem _ hb), ?_⟩
        exact (boundedCoeff_iff B (fun a => test ((a : L) + y * evalWord y c))).mpr
          ⟨a, bound a List.mem_cons_self, hit⟩

variable [DecidableEq L]

private theorem stopsDegree (y : L) (B : ℕ → ℕ) (D : ℕ) :
    ∃ n, D < n ∨ wordTest y (B n) n (fun t => decide (t = 0)) = true :=
  ⟨D + 1, .inl (Nat.lt_succ_self _)⟩

/-- Return the first successful degree, or D + 1 if the search fails. -/
def firstDegreeAt (y : L) (B : ℕ → ℕ) (D : ℕ) : ℕ :=
  Nat.find (stopsDegree y B D)

theorem firstDegreeAt_spec (y : L) (B : ℕ → ℕ) (D : ℕ) (hy : IsIntegral ℤ y)
    (hb : ∀ i, ((minpoly ℤ y).coeff i).natAbs ≤ B (minpoly ℤ y).natDegree)
    (hd : (minpoly ℤ y).natDegree ≤ D) :
    firstDegreeAt y B D = (minpoly ℤ y).natDegree := by
  unfold firstDegreeAt
  apply le_antisymm
  · apply Nat.find_min' (stopsDegree y B D)
    right
    rw [wordTest_iff]
    refine ⟨List.ofFn (fun i : Fin (minpoly ℤ y).natDegree => (minpoly ℤ y).coeff i.val),
      List.length_ofFn, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hb i.val
    · rw [decide_eq_true_eq, evalWord_eq, monicRelation_ofFn _ (minpoly.monic hy)]
      exact minpoly.aeval _ _
  · rcases Nat.find_spec (stopsDegree y B D) with past | hit
    · exact hd.trans past.le
    rw [wordTest_iff] at hit
    obtain ⟨c, length, _, root⟩ := hit
    rw [decide_eq_true_eq, evalWord_eq] at root
    have le := natDegree_le_natDegree (minpoly.min ℤ y (monicRelation_monic c) root)
    rwa [monicRelation_degree, length] at le

/-- Version with a common bound for the coefficients in every degree. -/
def firstDegree (y : L) (B D : ℕ) : ℕ := firstDegreeAt y (fun _ => B) D

theorem firstDegree_spec (y : L) (B D : ℕ) (hy : IsIntegral ℤ y)
    (hb : ∀ i, ((minpoly ℤ y).coeff i).natAbs ≤ B)
    (hd : (minpoly ℤ y).natDegree ≤ D) :
    firstDegree y B D = (minpoly ℤ y).natDegree :=
  firstDegreeAt_spec y (fun _ => B) D hy hb hd

end Q476.Algo.Absolute
