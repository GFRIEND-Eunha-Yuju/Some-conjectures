import Q476.CurveBivariate

namespace Q476.CurveBivariate

open Q476.Algo Q476.CurveBranchSearch

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] {D N d : ℕ}

private theorem pack (charts : List (Fin d → PolyExpr (Fin d) L)) (m : ℕ)
    (C : DNF (Fin d) L) (x y : NormalPoint L d) (hx : DNF.Holds C x.val)
    (run : partialIterate (projectiveStep charts) m x = some y) :
    ∃ z : Fin (m+1) × Fin d → L, DNF.Holds (startsIn charts m C) z ∧
      (fun i => z (0,i)) = x.val ∧ (fun i => z (Fin.last m,i)) = y.val := by
  obtain ⟨z,hz,a,b⟩ := (pathFormula_iff charts m x y).mpr run
  refine ⟨z,?_,a,b⟩
  rw [startsIn, DNF.holds_inter, DNF.holds_rename, a]
  exact ⟨hz,hx⟩

private theorem unpack (charts : List (Fin d → PolyExpr (Fin d) L)) (m : ℕ)
    (C : DNF (Fin d) L) (z : Fin (m+1) × Fin d → L)
    (hz : DNF.Holds (startsIn charts m C) z) :
    ∃ x y : NormalPoint L d, (fun i => z (0,i)) = x.val ∧
      (fun i => z (Fin.last m,i)) = y.val ∧ DNF.Holds C x.val ∧
      partialIterate (projectiveStep charts) m x = some y := by
  rw [startsIn, DNF.holds_inter, DNF.holds_rename] at hz
  obtain ⟨x,y,a,b,run⟩ := pathFormula_points charts m z hz.1
  exact ⟨x,y,a,b,a ▸ hz.2,run⟩

def stepTest (charts : List (Fin d → PolyExpr (Fin d) L)) (m : ℕ)
    (C : DNF (Fin d) L) (i : Fin d) (p q : Table L D N) (S : List L) : Bool :=
  DNF.subset (@polynomialDecision L _ _ _ _ _) (startsIn charts m C)
    (listedValues S (0,i) ++ formula p q (0,i) (Fin.last m,i))

theorem stepTest_iff (charts : List (Fin d → PolyExpr (Fin d) L)) (m : ℕ)
    (C : DNF (Fin d) L) (i : Fin d) (p q : Table L D N) (S : List L) :
    stepTest charts m C i p q S = true ↔
      ∀ x y : NormalPoint L d, DNF.Holds C x.val →
        partialIterate (projectiveStep charts) m x = some y →
        x.val i ∈ S ∨ Valid p q (x.val i) (y.val i) := by
  simp only [stepTest, DNF.subset_iff (@polynomialDecision L _ _ _ _ _)
    (@polynomialDecision_iff L _ _ _ _ _), DNF.holds_append, listedValues_iff, formula_iff]
  constructor
  · intro h x y hx run
    obtain ⟨z,hz,first,last⟩ := pack charts m C x y hx run
    rw [← first, ← last]
    exact h z hz
  · intro h z hz
    obtain ⟨x,y,first,last,hx,run⟩ := unpack charts m C z hz
    have ok := h x y hx run
    rw [← first, ← last] at ok
    exact ok

def targetTest (charts : List (Fin d → PolyExpr (Fin d) L)) (r : ℕ)
    (C H : DNF (Fin d) L) (i : Fin d) (S : List L) : Bool :=
  DNF.subset (@polynomialDecision L _ _ _ _ _)
    (DNF.inter (startsIn charts r C) (DNF.rename (fun t => (Fin.last r,t)) H))
    (listedValues S (0,i))

theorem targetTest_iff (charts : List (Fin d → PolyExpr (Fin d) L)) (r : ℕ)
    (C H : DNF (Fin d) L) (i : Fin d) (S : List L) :
    targetTest charts r C H i S = true ↔
      ∀ x y : NormalPoint L d, DNF.Holds C x.val →
        partialIterate (projectiveStep charts) r x = some y →
        DNF.Holds H y.val → x.val i ∈ S := by
  simp only [targetTest, DNF.subset_iff (@polynomialDecision L _ _ _ _ _)
    (@polynomialDecision_iff L _ _ _ _ _), DNF.holds_inter, DNF.holds_rename,
    listedValues_iff]
  constructor
  · intro h x y hx run hit
    obtain ⟨z,hz,first,last⟩ := pack charts r C x y hx run
    rw [← first]
    rw [← last] at hit
    exact h z ⟨hz, hit⟩
  · rintro h z ⟨hz,hit⟩
    obtain ⟨x,y,first,last,hx,run⟩ := unpack charts r C z hz
    have ok := h x y hx run
    rw [← first, ← last] at ok
    exact ok hit

def seed (code : L → ℕ) (charts : List (Fin d → PolyExpr (Fin d) L))
    (j : ℕ) (x : NormalPoint L d) (i : Fin d) (B n : ℕ) : Bool :=
  (List.range 3).all fun l =>
    match partialIterate (projectiveStep charts) (j * (n+l)) x with
    | none => false
    | some y => decide (B < code (y.val i))

theorem seed_iff (code : L → ℕ) (charts : List (Fin d → PolyExpr (Fin d) L))
    (j : ℕ) (x : ℕ → NormalPoint L d)
    (run : ∀ t, partialIterate (projectiveStep charts) j (x t) = some (x (t+1)))
    (i : Fin d) (B n : ℕ) :
    seed code charts j (x 0) i B n = true ↔
      ∀ l < 3, B < code ((x (n+l)).val i) := by
  simp only [seed, List.all_eq_true, List.mem_range, CurveTail.at_index charts j x run,
    decide_eq_true_eq]

end Q476.CurveBivariate
