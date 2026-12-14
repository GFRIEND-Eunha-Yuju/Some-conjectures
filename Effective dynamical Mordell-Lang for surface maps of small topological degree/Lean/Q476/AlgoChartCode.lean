import Q476.UnitIdeal

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {K : Type*} [Field K] {d : ℕ}

/-- Retain only the terms of the specified degree. -/
def degreeExpr (n : ℕ) : UnitIdeal.Code d K → PolyExpr (Fin d) K
  | [] => .const 0
  | (a, w) :: l =>
      if n = w.length then .add (UnitIdeal.term a w) (degreeExpr n l) else degreeExpr n l

theorem term_homogeneous (a : K) (w : List (Fin d)) :
    (UnitIdeal.term a w).toMv.IsHomogeneous w.length := by
  induction w with
  | nil => exact isHomogeneous_C _ a
  | cons i w ih => exact ih.mul (isHomogeneous_X K i)

theorem degreeExpr_homogeneous (n : ℕ) (l : UnitIdeal.Code d K) :
    (degreeExpr n l).toMv.IsHomogeneous n := by
  induction l with
  | nil =>
    simp only [degreeExpr, PolyExpr.toMv, map_zero]
    exact isHomogeneous_zero _ _ _
  | cons t l ih =>
    obtain ⟨a, w⟩ := t
    rw [degreeExpr]
    split
    · rename_i h
      rw [PolyExpr.toMv]
      exact (show (UnitIdeal.term a w).toMv.IsHomogeneous n by
        rw [h]; exact term_homogeneous a w).add ih
    · exact ih

theorem degreeExpr_spec (n : ℕ) (l : UnitIdeal.Code d K) :
    (degreeExpr n l).toMv = homogeneousComponent n (UnitIdeal.expression l).toMv := by
  induction l with
  | nil => simp [degreeExpr, UnitIdeal.expression, PolyExpr.toMv]
  | cons t l ih =>
    obtain ⟨a, w⟩ := t
    have term : homogeneousComponent n (UnitIdeal.term a w).toMv =
        if n = w.length then (UnitIdeal.term a w).toMv else 0 :=
      homogeneousComponent_of_mem (n := w.length) (term_homogeneous a w)
    rw [UnitIdeal.expression, PolyExpr.toMv, map_add, term, ← ih, degreeExpr]
    by_cases h : n = w.length <;> simp only [h, if_true, if_false, PolyExpr.toMv, zero_add]

abbrev ChartCode (K : Type*) (d : ℕ) := ℕ × List (UnitIdeal.Code d K)

def readChart (a : ChartCode K d) (i : Fin d) : PolyExpr (Fin d) K :=
  degreeExpr a.1 (a.2[i.val]?.getD [])

theorem readChart_homogeneous (a : ChartCode K d) :
    ∃ n, ∀ i, (readChart a i).toMv.IsHomogeneous n :=
  ⟨a.1, fun _ => degreeExpr_homogeneous _ _⟩

theorem readChart_onto (G : Fin d → MvPolynomial (Fin d) K)
    (homogeneous : ∃ n, ∀ i, (G i).IsHomogeneous n) :
    ∃ a : ChartCode K d, ∀ i, (readChart a i).toMv = G i := by
  obtain ⟨n, hn⟩ := homogeneous
  choose l hl using fun i => UnitIdeal.onto (G i)
  refine ⟨(n, List.ofFn l), ?_⟩
  intro i
  have h : homogeneousComponent n (G i) = G i := by
    rw [homogeneousComponent_of_mem (n := n) (hn i), if_pos rfl]
  simp [readChart, i.isLt, degreeExpr_spec, hl, h]

end Q476.Algo.LocalCharts
