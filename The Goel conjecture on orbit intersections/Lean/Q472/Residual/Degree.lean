import Q472.FieldModel.Lists

/-!
An executable degree bound for the residual equations. Taking the largest
coefficient-list length also covers zero polynomials and trailing zeroes.
-/

namespace Q472.Residual.Degree

theorem poly_le {K : Type*} [Field K] (l : List K) :
    (FieldModel.Lists.poly l).natDegree ≤ l.length := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [FieldModel.Lists.coeff_poly, List.getElem?_eq_none (Nat.le_of_lt hk),
    Option.getD_none]

def maximum {K : Type*} (xs : List (List K)) : ℕ :=
  xs.foldr (fun l n => max l.length n) 0

theorem le_maximum {K : Type*} [Field K] (xs : List (List K)) (l : List K)
    (hl : l ∈ xs) : (FieldModel.Lists.poly l).natDegree ≤ maximum xs := by
  induction xs with
  | nil => simp at hl
  | cons a xs ih =>
    change _ ≤ max a.length (maximum xs)
    rcases List.mem_cons.mp hl with he | hm
    · rw [he]
      exact (poly_le a).trans (le_max_left _ _)
    · exact (ih hm).trans (le_max_right _ _)

end Q472.Residual.Degree
