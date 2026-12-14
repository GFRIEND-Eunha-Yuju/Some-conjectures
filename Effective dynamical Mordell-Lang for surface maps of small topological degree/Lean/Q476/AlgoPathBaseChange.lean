import Q476.AlgoBaseChange
import Q476.AlgoPath
import Batteries.Tactic.OpenPrivate

/-! Coefficient extension commutes with the construction of the ordered
chart formula and of every finite path formula, including length zero. -/

namespace Q476.Algo

variable {K L : Type*} [Field K] [Field L] {σ : Type} {d : ℕ} (φ : K →+* L)

namespace ChartFormula

open private difference normalTests vanish outputClause output from Q476.AlgoChartFormula

theorem baseChange_normal (coords : Fin d → σ) :
    DNF.baseChange φ (normal coords) = normal coords := by
  simp [DNF.baseChange, normal, Clause.baseChange, normalTests, difference,
    List.map_map, Function.comp_def, PolyExpr.mapCoeffs]

private theorem baseChange_vanish (source : Fin d → σ) (chart : Fin d → PolyExpr (Fin d) K) :
    DNF.baseChange φ (vanish source chart) = vanish source (mapChart φ chart) := by
  simp [DNF.baseChange, vanish, Clause.baseChange, List.map_map, Function.comp_def,
    PolyExpr.mapCoeffs_reindex, mapChart]

private theorem baseChange_output (source target : Fin d → σ)
    (chart : Fin d → PolyExpr (Fin d) K) :
    DNF.baseChange φ (output source target chart) =
      output source target (mapChart φ chart) := by
  simp [DNF.baseChange, output, outputClause, Clause.baseChange, normalTests, difference,
    List.map_map, Function.comp_def, PolyExpr.mapCoeffs_reindex, PolyExpr.mapCoeffs, mapChart]

theorem baseChange_ordered (source target : Fin d → σ)
    (charts : List (Fin d → PolyExpr (Fin d) K)) :
    DNF.baseChange φ (ordered source target charts) =
      ordered source target (charts.map (mapChart φ)) := by
  induction charts with
  | nil => simp [ordered, DNF.baseChange]
  | cons chart rest ih =>
    rw [List.map_cons, ordered, ordered, DNF.baseChange_append, DNF.baseChange_inter,
      baseChange_output, baseChange_vanish, ih]

end ChartFormula

theorem baseChange_chartFormula (source target : Fin d → σ)
    (charts : List (Fin d → PolyExpr (Fin d) K)) :
    DNF.baseChange φ (chartFormula source target charts) =
      chartFormula source target (charts.map (mapChart φ)) := by
  rw [chartFormula, chartFormula, DNF.baseChange_inter, ChartFormula.baseChange_normal,
    ChartFormula.baseChange_ordered]

theorem baseChange_pathFormula (charts : List (Fin d → PolyExpr (Fin d) K)) (m : ℕ) :
    DNF.baseChange φ (pathFormula charts m) = pathFormula (charts.map (mapChart φ)) m := by
  induction m with
  | zero => simp only [pathFormula, ChartFormula.baseChange_normal]
  | succ m ih =>
    simp only [pathFormula, DNF.baseChange_inter, baseChange_chartFormula, DNF.baseChange_rename, ih]

end Q476.Algo
