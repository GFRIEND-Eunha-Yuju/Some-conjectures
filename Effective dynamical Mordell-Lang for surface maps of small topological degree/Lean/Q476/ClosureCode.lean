import Q476.AlgoEncoding
import Q476.GeometricFormula

/-! Enumeration of coefficient lists for adjoining roots. At stage n only
variables from earlier stages can occur in these coefficients. -/

namespace Q476.Algo.Closure

open FiniteVariables

variable {K : Type*}

private theorem finite_bound (xs : List ℕ) : ∃ m : ℕ, ∀ i ∈ xs, i < m := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max (a + 1) m, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (hm i hi) (le_max_right _ _)

/-- The second coordinate of the stage number pads the enumeration so that
each list can be requested after all its variable indices have appeared. -/
def coeff (K : Type*) [Field K] [Encodable K] (n : ℕ) : List (PolyExpr ℕ K) :=
  let ps := (Encodable.decode (α := List (PolyExpr ℕ K)) (Nat.unpair n).1).getD []
  if (variableList ps).all (fun i => decide (i < n)) then ps else []

variable [Field K] [Encodable K]

theorem coeff_lt (n : ℕ) (p : PolyExpr ℕ K) (hp : p ∈ coeff K n)
    (i : ℕ) (hi : i ∈ occurrences p) : i < n := by
  simp only [coeff] at hp
  split at hp
  · rename_i h
    exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_flatMap.mpr ⟨p, hp, hi⟩))
  · simp at hp

theorem coeff_onto (ps : List (PolyExpr ℕ K)) : ∃ n, coeff K n = ps := by
  obtain ⟨m, hm⟩ := finite_bound (variableList ps)
  refine ⟨Nat.pair (Encodable.encode ps) m, ?_⟩
  simp only [coeff, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  refine if_pos (List.all_eq_true.mpr ?_)
  intro i hi
  exact decide_eq_true (lt_of_lt_of_le (hm i hi) (Nat.right_le_pair _ _))

end Q476.Algo.Closure
