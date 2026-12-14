import Q476.AlgoJetEquations

/-! A missed point is a common zero of the input equations, all proposed
chart coordinates and one of the local division systems. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial GeometricSearch

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}

variable (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  (N : ℕ) (charts : List (Fin d → PolyExpr (Fin d) K))

private def missed (j : Fin d) : List (PolyExpr (Fin d ⊕ JetVars d E.length N) K) :=
  (E ++ charts.flatMap (fun G => List.ofFn G)).map (PolyExpr.reindex Sum.inl) ++
    jetEquations E F N j

private theorem missed_iff (j : Fin d) :
    feasible (missed E F N charts j) = true ↔
      ∃ x : Fin d → AlgebraicClosure K, (∀ q ∈ E, aeval x q.toMv = 0) ∧
        Jet E F N x j ∧ ∀ G ∈ charts, ∀ i, aeval x (G i).toMv = 0 := by
  rw [feasible_iff (L := AlgebraicClosure K)]
  constructor
  · rintro ⟨z, hz⟩
    have point : ∀ q ∈ E ++ charts.flatMap (fun G => List.ofFn G),
        aeval (fun i => z (Sum.inl i)) q.toMv = 0 := by
      intro q hq
      rw [← eval_reindex Sum.inl q z]
      exact hz _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    refine ⟨fun i => z (Sum.inl i), fun q hq => point q (List.mem_append.mpr (.inl hq)),
      (jet_iff E F N _ j).mpr ⟨fun a => z (Sum.inr a), ?_⟩, ?_⟩
    · intro q hq
      have hz' : Sum.elim (fun i => z (Sum.inl i)) (fun a => z (Sum.inr a)) = z := by
        funext i
        cases i <;> rfl
      rw [hz']
      exact hz _ (List.mem_append.mpr (.inr hq))
    · intro G hG i
      exact point _ (List.mem_append.mpr (.inr
        (List.mem_flatMap.mpr ⟨G, hG, List.mem_ofFn.mpr ⟨i, rfl⟩⟩)))
  · rintro ⟨x, hx, hjet, hcharts⟩
    obtain ⟨u, hu⟩ := (jet_iff E F N x j).mp hjet
    refine ⟨Sum.elim x u, ?_⟩
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      rw [eval_reindex]
      rcases List.mem_append.mp hp with hp | hp
      · exact hx _ hp
      · obtain ⟨G, hG, h⟩ := List.mem_flatMap.mp hp
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
        exact hcharts G hG i
    · exact hu q h

def checkCover : Bool :=
  decide (∀ j : Fin d, feasible (missed E F N charts j) ≠ true)

theorem checkCover_iff :
    checkCover E F N charts = true ↔
      ∀ x : Fin d → AlgebraicClosure K, (∀ q ∈ E, aeval x q.toMv = 0) →
        (∃ j, Jet E F N x j) → ∃ G ∈ charts, ∃ i, aeval x (G i).toMv ≠ 0 := by
  rw [checkCover, decide_eq_true_eq]
  constructor
  · rintro h x hx ⟨j, hj⟩
    by_contra! hzero
    exact h j ((missed_iff E F N charts j).mpr ⟨x, hx, hj, hzero⟩)
  · intro h j hj
    obtain ⟨x, hx, hjet, hzero⟩ := (missed_iff E F N charts j).mp hj
    obtain ⟨G, hG, i, hi⟩ := h x hx ⟨j, hjet⟩
    exact hi (hzero G hG i)

end Q476.Algo.LocalCharts
