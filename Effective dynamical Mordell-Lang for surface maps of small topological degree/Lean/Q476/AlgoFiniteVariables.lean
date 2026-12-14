import Q476.AlgoConstructible

/-! Reduce a polynomial system to finitely many numbered variables by reading
the expression trees. The numbering does not enumerate the ambient variable type. -/

namespace Q476.Algo

variable {K : Type*}

namespace FiniteVariables

variable {σ : Type}

def occurrences : PolyExpr σ K → List σ
  | .const _ => []
  | .var i => [i]
  | .add p q => occurrences p ++ occurrences q
  | .mul p q => occurrences p ++ occurrences q
  | .pow p _ => occurrences p

def variableList (ps : List (PolyExpr σ K)) : List σ :=
  ps.flatMap occurrences

theorem value_eq_of_agree [CommSemiring K] (p : PolyExpr σ K) (x y : σ → K)
    (agree : ∀ i ∈ occurrences p, x i = y i) : p.value x = p.value y := by
  induction p with
  | const _ => rfl
  | var i => exact agree i (by simp [occurrences])
  | add p q hp hq =>
    change p.value x + q.value x = p.value y + q.value y
    exact congrArg₂ (· + ·)
      (hp fun i hi => agree i (List.mem_append.mpr (.inl hi)))
      (hq fun i hi => agree i (List.mem_append.mpr (.inr hi)))
  | mul p q hp hq =>
    change p.value x * q.value x = p.value y * q.value y
    exact congrArg₂ (· * ·)
      (hp fun i hi => agree i (List.mem_append.mpr (.inl hi)))
      (hq fun i hi => agree i (List.mem_append.mpr (.inr hi)))
  | pow p n hp =>
    change p.value x ^ n = p.value y ^ n
    rw [hp agree]

variable [DecidableEq σ]

/-- Duplicates share their first index. The final index is reserved for a
variable that does not occur in the system. -/
def index (vars : List σ) (i : σ) : Fin (vars.length + 1) :=
  ⟨vars.idxOf i, Nat.lt_succ_of_le List.idxOf_le_length⟩

def numbered (ps : List (PolyExpr σ K)) :
    List (PolyExpr (Fin ((variableList ps).length + 1)) K) :=
  ps.map (PolyExpr.reindex (index (variableList ps)))

def assignment [Zero K] (vars : List σ) (x : σ → K) (i : Fin (vars.length + 1)) : K :=
  (vars[i.val]?.map x).getD 0

theorem assignment_index [Zero K] (vars : List σ) (x : σ → K) (i : σ) (hi : i ∈ vars) :
    assignment vars x (index vars i) = x i := by
  have hlt := List.idxOf_lt_length_of_mem hi
  change (vars[vars.idxOf i]?.map x).getD 0 = x i
  simp [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

theorem numbered_iff [CommSemiring K] (ps : List (PolyExpr σ K)) :
    (∃ y : Fin ((variableList ps).length + 1) → K, ∀ p ∈ numbered ps, p.value y = 0) ↔
      ∃ x : σ → K, ∀ p ∈ ps, p.value x = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i => y (index (variableList ps) i), ?_⟩
    intro p hp
    rw [← PolyExpr.value_reindex (index (variableList ps)) p y]
    exact hy _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · rintro ⟨x, hx⟩
    refine ⟨assignment (variableList ps) x, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [PolyExpr.value_reindex]
    refine (value_eq_of_agree p _ x ?_).trans (hx p hp)
    intro i hi
    exact assignment_index (variableList ps) x i (List.mem_flatMap.mpr ⟨p, hp, hi⟩)

end FiniteVariables

def finiteZeroSystem (finZero : ∀ n : ℕ, List (PolyExpr (Fin n) K) → Bool)
    {σ : Type} [Fintype σ] [DecidableEq σ] (ps : List (PolyExpr σ K)) : Bool :=
  finZero ((FiniteVariables.variableList ps).length + 1) (FiniteVariables.numbered ps)

theorem finiteZeroSystem_iff [CommSemiring K]
    (finZero : ∀ n : ℕ, List (PolyExpr (Fin n) K) → Bool)
    (correct : ∀ n (ps : List (PolyExpr (Fin n) K)),
      finZero n ps = true ↔ ∃ x : Fin n → K, ∀ p ∈ ps, p.value x = 0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (ps : List (PolyExpr σ K)) :
    finiteZeroSystem finZero ps = true ↔ ∃ x : σ → K, ∀ p ∈ ps, p.value x = 0 :=
  (correct _ (FiniteVariables.numbered ps)).trans (FiniteVariables.numbered_iff ps)

end Q476.Algo
