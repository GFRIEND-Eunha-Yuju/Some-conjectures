import Q476.AlgoGoodMasks
import Q476.AlgoMaskRealized
import Q476.AlgoMaskEquations

/-! Recover equations of components from finite traces. Repetitions are allowed. -/

namespace Q476.Algo

variable {K : Type*} [Field K] {d m n : ℕ}

def combination (B : Fin m → PolyExpr (Fin d) K) (c : Fin m → K) :
    PolyExpr (Fin d) K :=
  UnitIdeal.sumExpr (List.ofFn fun i : Fin m => .mul (.const (c i)) (B i))

private theorem combination_sum (ps : List (PolyExpr (Fin d) K)) (x : Fin d → K) :
    (UnitIdeal.sumExpr ps).value x = (ps.map (fun p => p.value x)).sum := by
  induction ps <;> simp [UnitIdeal.sumExpr, PolyExpr.value, *]

theorem combination_value (B : Fin m → PolyExpr (Fin d) K) (c : Fin m → K) (x : Fin d → K) :
    (combination B c).value x = ∑ i, c i * (B i).value x := by
  simp [combination, combination_sum, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    PolyExpr.value]

variable [DecidableEq K]

def componentFormula (sample : Fin n → NormalPoint K d) (B : Fin m → PolyExpr (Fin d) K)
    (T : Finset (Fin n)) : DNF (Fin d) K :=
  let indices := (List.finRange n).filter (fun i => decide (i ∈ T))
  let rows := maskEquations (fun i (x : NormalPoint K d) => (B i).value x.val)
    (indices.map sample)
  [⟨rows.map (combination B), []⟩]

namespace MaskModel

variable {C : Type*} (model : MaskModel (NormalPoint K d) (Fin m → K) C (Fin n))
  (B : Fin m → PolyExpr (Fin d) K)
  (supportEq : ∀ c x, x ∈ model.support c ↔ ∑ i, c i * (B i).value x.val ≠ 0)

include supportEq in
theorem formula_of_represents {T : Finset (Fin n)} {part : C}
    (rep : model.Represents (T : Set (Fin n)) part) (x : NormalPoint K d) :
    DNF.Holds (componentFormula model.sample B T) x.val ↔ x ∈ model.part part := by
  have cover : ∀ s, s ∈ (List.finRange n).filter (fun i => decide (i ∈ T)) ↔
      s ∈ (T : Set (Fin n)) := by simp
  rw [model.point_maskEquations_iff (fun i p => (B i).value p.val) supportEq rep _ cover x]
  simp [componentFormula, DNF.Holds, Clause.Holds, combination_value]

variable [CharZero K] [Encodable K] [IsAlgClosed K]

include supportEq in
theorem realization (T : Finset (Fin n)) :
    maskRealized model.sample (fun i p => (B i).value p.val) T = true ↔
      model.Realized (T : Set (Fin n)) := by
  rw [maskRealized_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, Set.ext fun i => ?_⟩
    exact (supportEq c (model.sample i)).trans (hc i).symm
  · rintro ⟨c, hc⟩
    refine ⟨c, fun i => ?_⟩
    exact (Set.ext_iff.mp hc i).symm.trans (supportEq c (model.sample i))

end MaskModel

variable [CharZero K] [Encodable K] [IsAlgClosed K]

def recoverComponents (sample : Fin n → NormalPoint K d) (B : Fin m → PolyExpr (Fin d) K) :
    List (DNF (Fin d) K) :=
  (goodMasks (List.finRange n) (maskRealized sample
    (fun i p => (B i).value p.val))).map (componentFormula sample B)

/-- Every returned system defines a component, and every component occurs. -/
theorem recoverComponents_spec {C : Type*}
    (model : MaskModel (NormalPoint K d) (Fin m → K) C (Fin n))
    (B : Fin m → PolyExpr (Fin d) K)
    (supportEq : ∀ c x, x ∈ model.support c ↔ ∑ i, c i * (B i).value x.val ≠ 0) :
    (∀ F ∈ recoverComponents model.sample B,
      ∃ part : C, ∀ x : NormalPoint K d, DNF.Holds F x.val ↔ x ∈ model.part part) ∧
    (∀ part : C, ∃ F ∈ recoverComponents model.sample B,
      ∀ x : NormalPoint K d, DNF.Holds F x.val ↔ x ∈ model.part part) := by
  have cover : ∀ s, s ∈ List.finRange n := by simp
  constructor
  · intro F hF
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hF
    have good := (model.mem_goodMasks_iff _ cover _ (model.realization B supportEq) T).mp hT
    obtain ⟨part, rep⟩ := model.represents_of_good good
    exact ⟨part, model.formula_of_represents B supportEq rep⟩
  · intro part
    obtain ⟨T, hT, rep⟩ :=
      model.component_in_goodMasks _ cover _ (model.realization B supportEq) part
    exact ⟨componentFormula model.sample B T, List.mem_map.mpr ⟨T, hT, rfl⟩,
      model.formula_of_represents B supportEq rep⟩

end Q476.Algo
