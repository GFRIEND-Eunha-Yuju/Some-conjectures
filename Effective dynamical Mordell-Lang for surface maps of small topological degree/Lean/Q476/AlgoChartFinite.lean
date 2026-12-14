import Q476.AlgoChartTest
import Q476.AlgoChartCode

namespace Q476.Algo.LocalCharts

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {d : ℕ}

/-- Finite generation of the ideal of all chart coordinates gives one
finite family that works simultaneously at every ideal. -/
theorem finite_coordinates {A : Type*} (valid : A → Prop) (coord : A → Fin d → R) :
    ∃ l : List A, (∀ a ∈ l, valid a) ∧ ∀ p : Ideal R,
      (∃ a, valid a ∧ ∃ i, coord a i ∉ p) → ∃ a ∈ l, ∃ i, coord a i ∉ p := by
  classical
  let S : Set R := {x | ∃ a, valid a ∧ ∃ i, coord a i = x}
  have reduce : ∀ x ∈ Submodule.span R S, ∃ l : List A, (∀ a ∈ l, valid a) ∧
      ∀ p : Ideal R, x ∉ p → ∃ a ∈ l, ∃ i, coord a i ∉ p := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, i, rfl⟩ := hx
      exact ⟨[a], by simpa using ha, fun _ h => ⟨a, by simp, i, h⟩⟩
    | zero => exact ⟨[], by simp, fun p h => (h p.zero_mem).elim⟩
    | add x y _ _ hx hy =>
      obtain ⟨l, hl, lx⟩ := hx
      obtain ⟨r, hr, ry⟩ := hy
      refine ⟨l ++ r, ?_, ?_⟩
      · intro a ha
        exact (List.mem_append.mp ha).elim (hl a) (hr a)
      · intro p h
        by_cases left : x ∈ p
        · obtain ⟨a, ha, i, hi⟩ := ry p (fun hy => h (p.add_mem left hy))
          exact ⟨a, List.mem_append.mpr (.inr ha), i, hi⟩
        · obtain ⟨a, ha, i, hi⟩ := lx p left
          exact ⟨a, List.mem_append.mpr (.inl ha), i, hi⟩
    | smul r x _ hx =>
      obtain ⟨l, hl, lx⟩ := hx
      exact ⟨l, hl, fun p h => lx p (fun hp => h (p.smul_mem r hp))⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (Submodule.span R S)
  have hs' (x : {x // x ∈ s}) : x.val ∈ Submodule.span R S := by
    rw [← hs]
    exact Submodule.subset_span x.property
  choose lists good detects using fun x : {x // x ∈ s} => reduce x.val (hs' x)
  refine ⟨s.attach.toList.flatMap lists, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp ha
    exact good x a hx
  · rintro p ⟨a, ha, i, hi⟩
    by_contra missing
    have incl : Submodule.span R S ≤ p := by
      rw [← hs]
      apply Submodule.span_le.mpr
      intro x hx
      by_contra bad
      obtain ⟨b, hb, j, hj⟩ := detects ⟨x, hx⟩ p bad
      exact missing ⟨b, List.mem_flatMap.mpr
        ⟨⟨x, hx⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), hb⟩, j, hj⟩
    exact hi (incl (Submodule.subset_span (show coord a i ∈ S from ⟨a, ha, i, rfl⟩)))

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K]

theorem finite_charts (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
    (π : MvPolynomial (Fin d) K →+* R) (present : Presentation E π)
    (localCharts : ∀ p : Ideal R, RegularAt (classes π F) p →
      ∃ G : Fin d → MvPolynomial (Fin d) K, (∃ n, ∀ i, (G i).IsHomogeneous n) ∧
        Cross (classes π F) (π ∘ G) ∧ ∃ i, π (G i) ∉ p) :
    ∃ l : List (ChartCode K d), (∀ a ∈ l, check E F (readChart a) = true) ∧
      ∀ p : Ideal R, RegularAt (classes π F) p →
        ∃ a ∈ l, ∃ i, classes π (readChart a) i ∉ p := by
  obtain ⟨l, valid, cover⟩ := finite_coordinates
    (fun a => check E F (readChart a) = true) (fun a => classes π (readChart a))
  refine ⟨l, valid, fun p hp => cover p ?_⟩
  obtain ⟨G, homogeneous, cross, i, hi⟩ := localCharts p hp
  obtain ⟨a, ha⟩ := readChart_onto G homogeneous
  have eq : classes π (readChart a) = π ∘ G := funext fun j => congrArg π (ha j)
  refine ⟨a, (check_iff E F π present _).mpr ?_, i, ?_⟩
  · rw [eq]
    exact cross
  · rw [eq]
    exact hi

end Q476.Algo.LocalCharts
