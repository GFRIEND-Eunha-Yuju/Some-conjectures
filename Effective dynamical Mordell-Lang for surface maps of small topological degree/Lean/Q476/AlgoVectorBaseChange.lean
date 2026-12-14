import Q476.AlgoBaseChange
import Q476.AlgoVectorFormula

/-! Transport the equations themselves, including at geometric points
whose coordinates do not belong to the field of definition. -/

namespace Q476.Algo.VectorCert

variable {σ : Type} {K L : Type*} [Field K] [Field L] {n d : ℕ}

private theorem baseChange_row (φ : K →+* L) (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (m e : ℕ) (i : Fin d) :
    Clause.baseChange φ (row x y p m e i) = row x y (mapChart φ p) m e i := by
  simp [Clause.baseChange, row, entry, mapChart, List.map_map, Function.comp_def,
    PolyExpr.mapCoeffs, PolyExpr.mapCoeffs_reindex]

private theorem baseChange_single (φ : K →+* L) (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (m e : ℕ) :
    DNF.baseChange φ (single x y p m e) = single x y (mapChart φ p) m e := by
  simp [DNF.baseChange, single, List.map_map, Function.comp_def, baseChange_row]

private theorem formula_cons (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (ps : List (Form K n d)) (m e : ℕ) :
    formula x y (p :: ps) m e = single x y p m e ++ formula x y ps m e := by
  simp [formula]

theorem baseChange_formula (φ : K →+* L) (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (ps : List (Form K n d)) (m e : ℕ) :
    DNF.baseChange φ (formula x y ps m e) = formula x y (ps.map (mapChart φ)) m e := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rw [formula_cons, DNF.baseChange_append, baseChange_single, ih, List.map_cons,
        formula_cons]

end Q476.Algo.VectorCert
