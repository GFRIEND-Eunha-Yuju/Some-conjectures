import Q472Search.Height

/-! Delete one nonzero term and divide the remaining terms by it. -/

namespace Q472Search

variable {K : Type} [Field K]

private theorem sum_scale (xs : List K) (a : K) :
    (xs.map fun x => x * a).sum = xs.sum * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, add_mul]

theorem normalized_zero_sum (a : K) (ha : a ≠ 0) (xs : List K)
    (hs : a + xs.sum = 0)
    (hn : ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0) :
    (xs.map fun x => x / a).sum = -1 ∧
      ∀ ys : List K, ys.Sublist (xs.map fun x => x / a) → ys ≠ [] → ys.sum ≠ 0 := by
  have back : ((xs.map fun x => x / a).map fun x => x * a) = xs := by
    simp only [List.map_map, Function.comp_def, div_mul_cancel₀ _ ha]
    change List.map id xs = xs
    rw [List.map_id]
  constructor
  · apply mul_right_cancel₀ ha
    rw [← sum_scale, back, neg_one_mul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs)
  · intro ys hy hne hz
    have hsub := hy.map (fun x => x * a)
    rw [back] at hsub
    exact hn _ hsub (by simpa using hne) (by rw [sum_scale, hz, zero_mul])

end Q472Search
