import QBase
namespace ELV
open Sum

theorem pyramid_graph {E : Type} [MetricSpace E] {n : ℕ}
    (p : Option (Fin 5 ⊕ Fin n) → E)
    (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (ha : ∀ i, dist (p none) (p (some i)) = s)
    (hl : ∀ i j, i ≠ j → dist (p (some (inl i))) (p (some (inl j))) ∈ ({s,t} : Finset ℝ))
    (ht : ∃ i j, dist (p (some (inl i))) (p (some (inl j))) = t)
    (hr : ∀ i j, dist (p (some (inr i))) (p (some (inr j))) < s)
    (hc : ∀ i j, dist (p (some (inl i))) (p (some (inr j))) < s) :
    IsTop p {s,t} 2 ∧
    (∀ i j, i ≠ j → (largeGraph p {s,t}).Adj (some (.inl i)) (some (.inl j))) ∧
    (∀ i j, ¬ (largeGraph p {s,t}).Adj (some (.inr i)) (some (.inr j))) ∧
    (∀ i j, ¬ (largeGraph p {s,t}).Adj (some (.inl i)) (some (.inr j))) ∧
    (∀ i, (largeGraph p {s,t}).Adj none (some i)) := by
  classical
  have small : ∀ u : ℝ, u < s → u ∉ ({s,t} : Finset ℝ) := by
    intro u hu
    simp [hu.ne, (hu.trans hst).ne]
  refine ⟨⟨by simp [hst.ne], ?_, ?_⟩, fun i j h => ⟨by simp [h], hl i j h⟩,
    fun i j h => small _ (hr i j) h.2, fun i j h => small _ (hc i j) h.2,
    fun i => ⟨by simp, by simp [ha]⟩⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨hs, none, some (.inl 0), ha _⟩
    · obtain ⟨i,j,h⟩ := ht
      exact ⟨hs.trans hst, some (.inl i), some (.inl j), h⟩
  · intro i j h u hu
    have le : s ≤ u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact le_rfl
      · exact hst.le
    apply lt_of_lt_of_le _ le
    by_cases he : i = j
    · simpa [he] using hs
    rcases i with _ | (i|i) <;> rcases j with _ | (j|j)
    · exact False.elim (he rfl)
    · simp [ha] at h
    · simp [ha] at h
    · rw [dist_comm] at h; simp [ha] at h
    · exact False.elim (h (hl i j (by simpa using he)))
    · exact hc i j
    · rw [dist_comm] at h; simp [ha] at h
    · rw [dist_comm]; exact hc j i
    · exact hr i j

abbrev Plane3 := EuclideanSpace ℝ (Fin 2)
abbrev Model3 := WithLp 2 (Plane3 × ℝ)

theorem pythag3 (u v : Plane3) (a b : ℝ) :
    dist (WithLp.toLp 2 (u,a)) (WithLp.toLp 2 (v,b)) ^ 2 =
    dist u v ^ 2 + (a-b)^2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp [dist_eq_norm, Real.norm_eq_abs, sq_abs]

end ELV
