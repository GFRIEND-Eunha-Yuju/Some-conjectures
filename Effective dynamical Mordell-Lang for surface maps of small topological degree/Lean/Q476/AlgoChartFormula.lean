import Q476.AlgoConstructible
import Q476.AlgoNormalize

/-! A formula for the graph of the ordered atlas on normalized tuples.
Both tuples are read from the given variables. The first nonzero entry of
the output supplies the pivot for all cross products. -/

namespace Q476.Algo

variable {σ : Type} {K : Type*} [Field K] {d : ℕ}

namespace ChartFormula

private def difference (p q : PolyExpr σ K) : PolyExpr σ K :=
  .add p (.mul (.const (-1)) q)

private theorem difference_zero (p q : PolyExpr σ K) (z : σ → K) :
    (difference p q).value z = 0 ↔ p.value z = q.value z := by
  simp [difference, PolyExpr.value, ← sub_eq_add_neg, sub_eq_zero]

private def normalTests (coords : Fin d → σ) (i : Fin d) : List (PolyExpr σ K) :=
  difference (.var (coords i)) (.const 1) ::
    ((List.finRange d).filter (fun j => decide (j < i))).map (fun j => .var (coords j))

private theorem normalTests_iff (coords : Fin d → σ) (i : Fin d) (z : σ → K) :
    (∀ p ∈ normalTests coords i, p.value z = 0) ↔
      z (coords i) = 1 ∧ ∀ j < i, z (coords j) = 0 := by
  simp [normalTests, difference_zero, PolyExpr.value]

def normal (coords : Fin d → σ) : DNF σ K :=
  (List.finRange d).map fun i => ⟨normalTests coords i, []⟩

theorem normal_iff (coords : Fin d → σ) (z : σ → K) :
    DNF.Holds (normal coords) z ↔
      ∃ i, z (coords i) = 1 ∧ ∀ j < i, z (coords j) = 0 := by
  simp [normal, DNF.Holds, Clause.Holds, normalTests_iff]

private def vanish (source : Fin d → σ) (chart : Fin d → PolyExpr (Fin d) K) :
    DNF σ K :=
  [⟨(List.finRange d).map (fun i => PolyExpr.reindex source (chart i)), []⟩]

private theorem vanish_iff (source : Fin d → σ) (chart : Fin d → PolyExpr (Fin d) K)
    (z : σ → K) :
    DNF.Holds (vanish source chart) z ↔ chartValue chart (fun i => z (source i)) = 0 := by
  simp [vanish, DNF.Holds, Clause.Holds, PolyExpr.value_reindex, chartValue, funext_iff]

private def outputClause (source target : Fin d → σ)
    (chart : Fin d → PolyExpr (Fin d) K) (i : Fin d) : Clause σ K where
  zeros := normalTests target i ++ (List.finRange d).map (fun j =>
    difference (.mul (PolyExpr.reindex source (chart i)) (.var (target j)))
      (.mul (PolyExpr.reindex source (chart j)) (.var (target i))))
  nonzeros := [PolyExpr.reindex source (chart i)]

private theorem zero_append (left right : List (PolyExpr σ K)) (z : σ → K) :
    (∀ p ∈ left ++ right, p.value z = 0) ↔
      (∀ p ∈ left, p.value z = 0) ∧ (∀ p ∈ right, p.value z = 0) := by
  simp [or_imp, forall_and]

private theorem outputClause_iff (source target : Fin d → σ)
    (chart : Fin d → PolyExpr (Fin d) K) (i : Fin d) (z : σ → K) :
    (outputClause source target chart i).Holds z ↔
      (z (target i) = 1 ∧ ∀ j < i, z (target j) = 0) ∧
      (∀ j, (chart i).value (fun k => z (source k)) * z (target j) =
        (chart j).value (fun k => z (source k)) * z (target i)) ∧
      (chart i).value (fun k => z (source k)) ≠ 0 := by
  simp only [Clause.Holds, outputClause, zero_append, normalTests_iff]
  simp [difference_zero, PolyExpr.value, PolyExpr.value_reindex, and_assoc]

private def output (source target : Fin d → σ) (chart : Fin d → PolyExpr (Fin d) K) :
    DNF σ K :=
  (List.finRange d).map (outputClause source target chart)

variable [DecidableEq K]

private theorem cross_iff (v y : Fin d → K) :
    (∃ i, (y i = 1 ∧ ∀ j < i, y j = 0) ∧
      (∀ j, v i * y j = v j * y i) ∧ v i ≠ 0) ↔
      ∃ h : v ≠ 0, (decode ⟨v, h⟩).val = y := by
  constructor
  · rintro ⟨i, ⟨hi, before⟩, cross, nonzero⟩
    let p : NormalPoint K d := ⟨y, i, hi, before⟩
    have hv : v ≠ 0 := fun he => nonzero (congrFun he i)
    have scaled : ∀ j, v j = v i * y j := by
      intro j
      rw [cross j, hi, mul_one]
    have eq := decode_scaled ⟨p.val, normalPoint_ne_zero p⟩ ⟨v, hv⟩ (v i) nonzero scaled
    rw [decode_normal p] at eq
    exact ⟨hv, congrArg Subtype.val eq.symm⟩
  · rintro ⟨hv, rfl⟩
    let w : {t : Fin d → K // t ≠ 0} := ⟨v, hv⟩
    obtain ⟨i, hi, before⟩ := (decode w).property
    refine ⟨i, ⟨hi, before⟩, ?_, ?_⟩
    · intro j
      change v i * (v j / v (pivot w)) = v j * (v i / v (pivot w))
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (v i)]
    · intro hz
      change v i / v (pivot w) = 1 at hi
      rw [hz, zero_div] at hi
      exact zero_ne_one hi

private theorem output_iff (source target : Fin d → σ)
    (chart : Fin d → PolyExpr (Fin d) K) (z : σ → K) :
    DNF.Holds (output source target chart) z ↔
      ∃ h : chartValue chart (fun i => z (source i)) ≠ 0,
        (decode ⟨chartValue chart (fun i => z (source i)), h⟩).val =
          fun i => z (target i) := by
  rw [← cross_iff]
  simp [output, DNF.Holds, outputClause_iff, chartValue]

/-- A later chart is used only if every preceding chart evaluates to zero. -/
def ordered (source target : Fin d → σ) :
    List (Fin d → PolyExpr (Fin d) K) → DNF σ K
  | [] => []
  | chart :: rest => output source target chart ++
      DNF.inter (vanish source chart) (ordered source target rest)

theorem ordered_iff (source target : Fin d → σ)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (z : σ → K) :
    DNF.Holds (ordered source target charts) z ↔
      (firstChart charts (fun i => z (source i))).map (fun v => (decode v).val) =
        some (fun i => z (target i)) := by
  induction charts with
  | nil => simp [ordered, DNF.Holds, firstChart]
  | cons chart rest ih =>
      rw [ordered, DNF.holds_append, DNF.holds_inter, output_iff, vanish_iff, firstChart, ih]
      by_cases h : chartValue chart (fun i => z (source i)) = 0
      · rw [dif_pos h]
        constructor
        · rintro (⟨hn, _⟩ | ⟨_, hs⟩)
          · exact (hn h).elim
          · exact hs
        · exact fun hs => .inr ⟨h, hs⟩
      · rw [dif_neg h]
        constructor
        · rintro (⟨_, he⟩ | ⟨hz, _⟩)
          · exact congrArg some he
          · exact (h hz).elim
        · exact fun he => .inl ⟨h, Option.some.inj he⟩

end ChartFormula

def chartFormula (source target : Fin d → σ)
    (charts : List (Fin d → PolyExpr (Fin d) K)) : DNF σ K :=
  DNF.inter (ChartFormula.normal source) (ChartFormula.ordered source target charts)

variable [DecidableEq K]

theorem chartFormula_iff (source target : Fin d → σ)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (z : σ → K) :
    DNF.Holds (chartFormula source target charts) z ↔
      ∃ x y : NormalPoint K d, x.val = (fun i => z (source i)) ∧
        y.val = (fun i => z (target i)) ∧ projectiveStep charts x = some y := by
  rw [chartFormula, DNF.holds_inter, ChartFormula.normal_iff, ChartFormula.ordered_iff]
  constructor
  · rintro ⟨hn, hs⟩
    cases h : firstChart charts (fun i => z (source i)) with
    | none => simp [h] at hs
    | some v =>
        rw [h] at hs
        refine ⟨⟨fun i => z (source i), hn⟩, decode v, rfl, Option.some.inj hs, ?_⟩
        change (firstChart charts (fun i => z (source i))).map decode = some (decode v)
        simp [h]
  · rintro ⟨x, y, hx, hy, hs⟩
    have normalized := x.property
    rw [hx] at normalized
    refine ⟨normalized, ?_⟩
    rw [← hx, ← hy]
    change (firstChart charts x.val).map decode = some y at hs
    cases h : firstChart charts x.val with
    | none => simp [h] at hs
    | some v =>
        rw [h] at hs
        exact congrArg some (congrArg Subtype.val (Option.some.inj hs))

/-- Evaluate the formula at a given tuple over a field with decidable equality. -/
def chartFormulaCheck (source target : Fin d → σ)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (z : σ → K) : Bool :=
  (chartFormula source target charts).any fun c =>
    c.zeros.all (fun p => decide (p.value z = 0)) &&
      c.nonzeros.all (fun p => decide (p.value z ≠ 0))

theorem chartFormulaCheck_iff (source target : Fin d → σ)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (z : σ → K) :
    chartFormulaCheck source target charts z = true ↔
      ∃ x y : NormalPoint K d, x.val = (fun i => z (source i)) ∧
        y.val = (fun i => z (target i)) ∧ projectiveStep charts x = some y := by
  rw [← chartFormula_iff]
  simp [chartFormulaCheck, DNF.Holds, Clause.Holds, List.any_eq_true, List.all_eq_true]

end Q476.Algo
