import Q474.Decision.SeriesPeriod

namespace Q474.Decision.FieldCode

open NumberField

private theorem length_le_flatten {α : Type*} {L : List (List α)} {l : List α} (h : l ∈ L) :
    l.length ≤ L.flatten.length := by
  induction L with
  | nil => simp at h
  | cons u us ih =>
    rw [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

variable {K : Type*} [Field K] [NumberField K] {a : K}

theorem flattenedCut_correct {u : SeriesInput} (z : 𝓞 K)
    {Hs : List (List (List K × K))}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1)
    (hi : SeriesRepresents a u.2 Hs.flatten) :
    ∃ N, seriesCut u = Part.some N ∧
      ∀ H ∈ Hs, (∀ t ∈ H, t.2 ∈ (placeSupport z).integer K) →
        ∀ m, N ≤ m → (seriesValue H (m + N.factorial) ∈ (placeSupport z).integer K ↔
          seriesValue H m ∈ (placeSupport z).integer K) := by
  obtain ⟨D, hd, hD, hall⟩ := seriesDen_correct hgen ha hr hi
  have hdegree := hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hgen)
  have hlen : u.2.length = Hs.flatten.length := List.Forall₂.length_eq hi
  let N := stateBound D (Module.finrank ℚ K) Hs.flatten.length
  refine ⟨N, by rw [seriesCut, hd, Part.map_some, hdegree, hlen], ?_⟩
  intro H hH hb m hm
  have hclear (v : K) (hv : v ∈ entries H) : IsIntegral ℤ ((D : K) * v) := by
    obtain ⟨t, ht, hv⟩ := List.mem_flatMap.mp hv
    exact hall v (List.mem_flatMap.mpr ⟨t, List.mem_flatten.mpr ⟨H, hH, ht⟩, hv⟩)
  have hle : stateBound D (Module.finrank ℚ K) H.length ≤ N :=
    Nat.pow_le_pow_right (Nat.pow_pos hD) (Nat.succ_le_succ (length_le_flatten hH))
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hle
  rw [hk]
  have hp := seriesValue_period z hb hD hclear
  exact Iff.of_eq (repeat_period
    (f := fun n => seriesValue H n ∈ (placeSupport z).integer K)
    (fun i hi => propext (hp i hi)) (hle.trans hm) k)

theorem classStep {P : ℕ → Prop} {w M N : ℕ} (hw : 0 < w)
    (h : ∀ r, r < w → ∀ m, max M N ≤ m →
      (P (w * (m + N.factorial) + r) ↔ P (w * m + r))) :
    ∀ n, max M N * w ≤ n → (P (n + w * N.factorial) ↔ P n) := by
  intro n hn
  have he := h (n % w) (Nat.mod_lt n hw) (n / w) ((Nat.le_div_iff_mul_le hw).mpr hn)
  rw [Nat.mul_add, Nat.add_right_comm, Nat.add_comm (w * (n / w)), Nat.mod_add_div] at he
  exact he

end Q474.Decision.FieldCode
