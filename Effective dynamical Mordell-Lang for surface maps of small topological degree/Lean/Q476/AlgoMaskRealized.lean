import Q476.AlgoBranches

/-! Realizability of a prescribed support on a finite sample by one
linear combination. Coefficients are shared across all sampled points. -/

namespace Q476.Algo

variable {X : Type*} {K : Type*} [Field K] {m n : ℕ}

private theorem mask_sum_value (ps : List (PolyExpr (Fin m) K)) (c : Fin m → K) :
    (UnitIdeal.sumExpr ps).value c = (ps.map (fun p => p.value c)).sum := by
  induction ps <;> simp [UnitIdeal.sumExpr, PolyExpr.value, *]

def maskLinear (B : Fin m → X → K) (x : X) : PolyExpr (Fin m) K :=
  UnitIdeal.sumExpr (List.ofFn fun i : Fin m => .mul (.var i) (.const (B i x)))

theorem maskLinear_value (B : Fin m → X → K) (x : X) (c : Fin m → K) :
    (maskLinear B x).value c = ∑ i, c i * B i x := by
  simp [maskLinear, mask_sum_value, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    PolyExpr.value]

def maskFormula (sample : Fin n → X) (B : Fin m → X → K) (T : Finset (Fin n)) :
    DNF (Fin m) K :=
  [⟨((List.finRange n).filter (fun s => decide (s ∉ T))).map (fun s => maskLinear B (sample s)),
    ((List.finRange n).filter (fun s => decide (s ∈ T))).map (fun s => maskLinear B (sample s))⟩]

theorem holds_maskFormula (sample : Fin n → X) (B : Fin m → X → K) (T : Finset (Fin n))
    (c : Fin m → K) :
    DNF.Holds (maskFormula sample B T) c ↔
      ∀ s : Fin n, s ∈ T ↔ (∑ i, c i * B i (sample s)) ≠ 0 := by
  have h : DNF.Holds (maskFormula sample B T) c ↔
      (∀ s : Fin n, s ∉ T → (∑ i, c i * B i (sample s)) = 0) ∧
      (∀ s : Fin n, s ∈ T → (∑ i, c i * B i (sample s)) ≠ 0) := by
    simp [DNF.Holds, Clause.Holds, maskFormula, maskLinear_value]
  rw [h]
  constructor
  · rintro ⟨hz, hn⟩ s
    refine ⟨hn s, ?_⟩
    intro hne
    by_contra hs
    exact hne (hz s hs)
  · intro hs
    refine ⟨?_, fun s => (hs s).mp⟩
    intro s hnot
    by_contra hne
    exact hnot ((hs s).mpr hne)

variable [DecidableEq K] [CharZero K] [Encodable K] [IsAlgClosed K]

def maskRealized (sample : Fin n → X) (B : Fin m → X → K) (T : Finset (Fin n)) : Bool :=
  DNF.sat (@polynomialDecision K _ _ _ _ _) (maskFormula sample B T)

theorem maskRealized_iff (sample : Fin n → X) (B : Fin m → X → K) (T : Finset (Fin n)) :
    maskRealized sample B T = true ↔ ∃ c : Fin m → K,
      ∀ s : Fin n, s ∈ T ↔ (∑ i, c i * B i (sample s)) ≠ 0 := by
  rw [maskRealized, DNF.sat_iff (@polynomialDecision K _ _ _ _ _)
    (@polynomialDecision_iff K _ _ _ _ _)]
  exact exists_congr (holds_maskFormula sample B T)

end Q476.Algo
