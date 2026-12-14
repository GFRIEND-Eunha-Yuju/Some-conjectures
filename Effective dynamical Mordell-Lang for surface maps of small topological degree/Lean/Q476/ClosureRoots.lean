import Q476.ClosureCode
import Q476.ClosureMonic

/-! The variable indexed by n is a root of a monic equation in earlier variables.
Every solution of the first n equations extends, keeping its first n coordinates. -/

namespace Q476.Algo.Closure

open MvPolynomial

variable {K : Type*} [Field K]

def hornerExpr (n : ℕ) (ps : List (PolyExpr ℕ K)) : PolyExpr ℕ K :=
  ps.foldr (fun p q => .add p (.mul (.var n) q)) (.const 1)

def rootExpr (n : ℕ) (ps : List (PolyExpr ℕ K)) : PolyExpr ℕ K :=
  if ps.isEmpty then .var n else hornerExpr n ps

variable {L : Type*} [Field L] [Algebra K L]

theorem hornerExpr_eval (n : ℕ) (ps : List (PolyExpr ℕ K)) (x : ℕ → L) :
    aeval x (hornerExpr n ps).toMv =
      horner (x n) (ps.map fun p => aeval x p.toMv) := by
  induction ps with
  | nil => simp [hornerExpr, horner, PolyExpr.toMv]
  | cons p ps ih =>
    change aeval x (p.toMv + X n * (hornerExpr n ps).toMv) =
      aeval x p.toMv + x n * horner (x n) (ps.map fun q => aeval x q.toMv)
    rw [map_add, map_mul, aeval_X, ih]

theorem rootExpr_eval (n : ℕ) (ps : List (PolyExpr ℕ K)) (x : ℕ → L) :
    aeval x (rootExpr n ps).toMv =
      rootVal (x n) (ps.map fun p => aeval x p.toMv) := by
  cases ps with
  | nil => simp [rootExpr, rootVal, PolyExpr.toMv]
  | cons p ps => exact hornerExpr_eval n (p :: ps) x

variable [Encodable K]

def equation (K : Type*) [Field K] [Encodable K] (n : ℕ) : PolyExpr ℕ K :=
  rootExpr n (coeff K n)

theorem coeff_agree [IsAlgClosed L] (m : ℕ) (x y : ℕ → L) (h : ∀ i < m, x i = y i) :
    ((coeff K m).map fun p => aeval x p.toMv) =
      ((coeff K m).map fun p => aeval y p.toMv) := by
  apply List.map_congr_left
  exact fun p hp => GeometricSearch.eval_agree p x y fun i hi => h i (coeff_lt m p hp i hi)

set_option maxHeartbeats 600000 in
theorem extend_equations [IsAlgClosed L] (n : ℕ) (x : ℕ → L)
    (hx : ∀ i < n, aeval x (equation K i).toMv = 0) :
    ∃ y : ℕ → L, (∀ m, aeval y (equation K m).toMv = 0) ∧ ∀ i < n, y i = x i := by
  classical
  choose root root_spec using (exists_rootVal (R := L))
  let past (m : ℕ) (u : ∀ i, i < m → L) (i : ℕ) : L :=
    if h : i < m then u i h else 0
  let step (m : ℕ) (u : ∀ i, i < m → L) : L :=
    if m < n then x m else
      root ((coeff K m).map fun p => aeval (past m u) p.toMv)
  let y : ℕ → L := WellFounded.fix Nat.lt_wfRel.wf step
  have step_eq (m : ℕ) : y m = step m (fun i _ => y i) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf step m
  have keep (i : ℕ) (hi : i < n) : y i = x i := by
    rw [step_eq]
    exact ite_eq_left hi
  refine ⟨y, ?_, keep⟩
  intro m
  rw [equation, rootExpr_eval]
  by_cases hm : m < n
  · rw [keep m hm, coeff_agree (K := K) m y x (fun i hi => keep i (lt_trans hi hm))]
    rw [← rootExpr_eval]
    exact hx m hm
  · let z := past m (fun i _ => y i)
    have agree (i : ℕ) (hi : i < m) : y i = z i := by simp [z, past, hi]
    have val : y m = root ((coeff K m).map fun p => aeval z p.toMv) :=
      (step_eq m).trans (ite_eq_right hm)
    rw [val, coeff_agree (K := K) m y z agree]
    exact root_spec _

end Q476.Algo.Closure
