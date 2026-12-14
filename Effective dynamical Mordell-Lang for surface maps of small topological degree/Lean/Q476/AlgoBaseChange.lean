import Q476.AlgoImplication

/-! Interpret Boolean polynomial tests over an algebraically closed extension.
Only coefficients change. The tuples tested over the extension need not descend. -/

namespace Q476.Algo

variable {K L : Type*} [Field K] [Field L] {σ τ : Type}

section
variable (φ : K →+* L)

theorem PolyExpr.mapCoeffs_reindex (e : σ → τ) (p : PolyExpr σ K) :
    (p.reindex e).mapCoeffs φ = (p.mapCoeffs φ).reindex e := by
  induction p <;> simp [PolyExpr.reindex, PolyExpr.mapCoeffs, *]

def Clause.baseChange (c : Clause σ K) : Clause σ L :=
  ⟨c.zeros.map (PolyExpr.mapCoeffs φ), c.nonzeros.map (PolyExpr.mapCoeffs φ)⟩

namespace DNF

def baseChange (F : DNF σ K) : DNF σ L := F.map (Clause.baseChange φ)

theorem baseChange_cons (c : Clause σ K) (F : DNF σ K) :
    baseChange φ (c :: F) = Clause.baseChange φ c :: baseChange φ F := rfl

theorem baseChange_append (F G : DNF σ K) :
    baseChange φ (F ++ G) = baseChange φ F ++ baseChange φ G := by
  simp [baseChange]

theorem baseChange_rename (e : σ → τ) (F : DNF σ K) :
    baseChange φ (rename e F) = rename e (baseChange φ F) := by
  simp [baseChange, rename, Clause.rename, Clause.baseChange, List.map_map,
    Function.comp_def, PolyExpr.mapCoeffs_reindex]

private theorem inter_cons_eq {R : Type*} [Field R] (c : Clause σ R) (F G : DNF σ R) :
    inter (c :: F) G = G.map (Clause.combine c) ++ inter F G := by
  simp [inter]

theorem baseChange_inter (F G : DNF σ K) :
    baseChange φ (inter F G) = inter (baseChange φ F) (baseChange φ G) := by
  induction F with
  | nil => simp [baseChange, inter]
  | cons c F ih =>
    rw [inter_cons_eq, baseChange_append, ih, baseChange_cons, inter_cons_eq]
    simp [baseChange, Clause.baseChange, Clause.combine, List.map_map, Function.comp_def]

theorem baseChange_negateClause (c : Clause σ K) :
    baseChange φ (negateClause c) = negateClause (Clause.baseChange φ c) := by
  simp [baseChange, negateClause, Clause.baseChange, List.map_map, Function.comp_def]

theorem baseChange_compl (F : DNF σ K) :
    baseChange φ (compl F) = compl (baseChange φ F) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    rw [compl, baseChange_inter, baseChange_negateClause, ih, baseChange_cons, compl]

theorem holds_baseChange_map (F : DNF σ K) (x : σ → K) :
    Holds (baseChange φ F) (φ ∘ x) ↔ Holds F x := by
  have h (c : Clause σ K) :
      Clause.Holds (Clause.baseChange φ c) (φ ∘ x) ↔ Clause.Holds c x := by
    simp [Clause.Holds, Clause.baseChange, PolyExpr.value_mapCoeffs]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact ⟨a, ha, (h a).mp hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, (h a).mpr hx⟩

end DNF
end

variable [Algebra K L]

theorem PolyExpr.value_baseChange (p : PolyExpr σ K) (x : σ → L) :
    (p.mapCoeffs (algebraMap K L)).value x = MvPolynomial.aeval x p.toMv := by
  induction p <;> simp [PolyExpr.mapCoeffs, PolyExpr.value, PolyExpr.toMv, *]

theorem DNF.holds_baseChange (F : DNF σ K) (x : σ → L) :
    DNF.Holds (DNF.baseChange (algebraMap K L) F) x ↔
      ∃ c ∈ F, GeometricSearch.HoldsOver c x := by
  have h (c : Clause σ K) :
      Clause.Holds (Clause.baseChange (algebraMap K L) c) x ↔
        GeometricSearch.HoldsOver c x := by
    simp [Clause.Holds, Clause.baseChange, PolyExpr.value_baseChange, GeometricSearch.HoldsOver]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact ⟨a, ha, (h a).mp hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, (h a).mpr hx⟩

variable [IsAlgClosed L] [DecidableEq σ] [DecidableEq K] [CharZero K] [Encodable K]

theorem GeometricSearch.sat_baseChange_iff (F : DNF σ K) :
    GeometricSearch.sat F = true ↔ ∃ x : σ → L, DNF.Holds (DNF.baseChange (algebraMap K L) F) x := by
  simp only [GeometricSearch.sat_iff (L := L), DNF.holds_baseChange]

theorem verifyImplication_geometric_iff (F G : DNF σ K) :
    verifyImplication F G = true ↔
      ∀ x : σ → L, DNF.Holds (DNF.baseChange (algebraMap K L) F) x →
        DNF.Holds (DNF.baseChange (algebraMap K L) G) x := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
  rw [verifyImplication, neg, GeometricSearch.sat_baseChange_iff (L := L),
    DNF.baseChange_inter, DNF.baseChange_compl]
  simp only [DNF.holds_inter, DNF.holds_compl]
  constructor
  · intro h x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  · rintro h ⟨x, hx, hn⟩
    exact hn (h x hx)

end Q476.Algo
