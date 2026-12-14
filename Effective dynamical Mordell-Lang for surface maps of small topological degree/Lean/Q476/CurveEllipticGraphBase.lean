import Q476.AlgoBaseChange
import Q476.CurveEllipticGraph
import Q476.CurveDifferenceConstant
import Q476.CurveEllipticBaseChange
import Batteries.Tactic.OpenPrivate

/-! Extending the coefficients of the translation test preserves its
ordered list of clauses. The constant for doubling is transported by
the additive map on points. -/

namespace Q476.CurveEllipticGraph

open Q476.Algo WeierstrassCurve Q476.CurveDifferenceConstant
open private diff same tupleTest output finiteSource secant branch finiteGraph from Q476.CurveEllipticGraph

variable {K F : Type*} [Field K] [Field F]

section
variable (φ : K →+* F)

private theorem map_diff (p q : PolyExpr (Fin 3 ⊕ Fin 3) K) :
    (diff p q).mapCoeffs φ = diff (p.mapCoeffs φ) (q.mapCoeffs φ) := by
  simp [diff, PolyExpr.mapCoeffs]

private theorem baseChange_same (p q : PolyExpr (Fin 3 ⊕ Fin 3) K) :
    DNF.baseChange φ (same p q) = same (p.mapCoeffs φ) (q.mapCoeffs φ) := by
  simp [same, DNF.baseChange, Clause.baseChange, map_diff]

private theorem baseChange_tuple (f : Fin 3 → Fin 3 ⊕ Fin 3)
    (v : Fin 3 → PolyExpr (Fin 3 ⊕ Fin 3) K) :
    DNF.baseChange φ (tupleTest f v) = tupleTest f (fun i => (v i).mapCoeffs φ) := by
  simp [tupleTest, DNF.baseChange, Clause.baseChange, List.map_map, Function.comp_def,
    map_diff, PolyExpr.mapCoeffs]

private theorem baseChange_output (v : Fin 3 → K) :
    DNF.baseChange φ (output v) = output (fun i => φ (v i)) := by
  simp only [output, baseChange_tuple, PolyExpr.mapCoeffs]

private theorem map_origin (i : Fin 3) :
    φ ((![0, 0, 0] : Fin 3 → K) i) = (![0, 0, 0] : Fin 3 → F) i := by
  fin_cases i <;> exact map_zero φ

private theorem baseChange_branch (i : Fin 3) (a : K) (yes no : DNF (Fin 3 ⊕ Fin 3) K) :
    DNF.baseChange φ (branch i a yes no) =
      branch i (φ a) (DNF.baseChange φ yes) (DNF.baseChange φ no) := by
  simp only [branch, DNF.baseChange_append, DNF.baseChange_inter, DNF.baseChange_compl,
    baseChange_same, PolyExpr.mapCoeffs]

end

variable [Algebra K F]

private theorem baseChange_finiteSource (W : WeierstrassCurve K) :
    DNF.baseChange (algebraMap K F) (finiteSource W) = finiteSource (W.baseChange F) := by
  simp only [finiteSource, DNF.baseChange_inter, baseChange_same, PolyExpr.mapCoeffs,
    map_one, WeierstrassCurve.baseChange, WeierstrassCurve.map]

private theorem baseChange_secant (W : WeierstrassCurve K) (a b : K) :
    DNF.baseChange (algebraMap K F) (secant W a b) =
      secant (W.baseChange F) (algebraMap K F a) (algebraMap K F b) := by
  simp only [secant, DNF.baseChange_inter, baseChange_same, map_diff, PolyExpr.mapCoeffs,
    map_one, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem point_lift (W : WeierstrassCurve K) (T : W.toAffine.Point) (i : Fin 3) :
    algebraMap K F (point T i) = point (liftPoint W.toAffine F T) i := by
  cases T with
  | zero => fin_cases i <;> exact map_zero (algebraMap K F)
  | some a b h =>
    fin_cases i
    · exact map_one (algebraMap K F)
    · rfl
    · rfl

variable [DecidableEq K] [DecidableEq F]

theorem liftPoint_add (W : WeierstrassCurve K) (P Q : W.toAffine.Point) :
    liftPoint W.toAffine F (P + Q) = liftPoint W.toAffine F P + liftPoint W.toAffine F Q := by
  let g := CurveEllipticBaseChange.map (W₀ := W) (W := W.baseChange F) (algebraMap K F) rfl
  have eq (T : W.toAffine.Point) : liftPoint W.toAffine F T = g T := by
    cases T <;> rfl
  simp only [eq, map_add]

private theorem baseChange_finiteGraph (W : WeierstrassCurve K) (T : W.toAffine.Point) :
    DNF.baseChange (algebraMap K F) (finiteGraph T) = finiteGraph (liftPoint W.toAffine F T) := by
  cases T with
  | zero =>
    simp only [liftPoint, finiteGraph, baseChange_tuple, PolyExpr.mapCoeffs]
  | some a b h =>
    have neg : algebraMap K F (W.toAffine.negY a b) =
        (W.baseChange F).toAffine.negY (algebraMap K F a) (algebraMap K F b) :=
      (Affine.map_negY (W' := W.toAffine) (algebraMap K F) a b).symm
    simp only [liftPoint_some, finiteGraph, baseChange_branch, baseChange_output,
      baseChange_secant, map_origin, point_lift, liftPoint_add, neg]

theorem baseChange_graph (W : WeierstrassCurve K) (T : W.toAffine.Point) :
    DNF.baseChange (algebraMap K F) (graph T) = graph (liftPoint W.toAffine F T) := by
  simp only [graph, DNF.baseChange_append, DNF.baseChange_inter, baseChange_tuple,
    PolyExpr.mapCoeffs, baseChange_output, point_lift, liftPoint_zero,
    baseChange_finiteSource, baseChange_finiteGraph]

theorem holds_baseChange_graph (W : WeierstrassCurve K) (T : W.toAffine.Point)
    (P Q : (W.baseChange F).toAffine.Point) :
    DNF.Holds (DNF.baseChange (algebraMap K F) (graph T)) (Sum.elim (point P) (point Q)) ↔
      Q = P + liftPoint W.toAffine F T := by
  rw [baseChange_graph, holds_graph]
  exact (point_injective (W := W.baseChange F)).eq_iff

end Q476.CurveEllipticGraph
