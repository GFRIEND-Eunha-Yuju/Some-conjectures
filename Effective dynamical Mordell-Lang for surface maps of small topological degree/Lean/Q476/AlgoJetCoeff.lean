import Q476.AlgoEquations
import Q476.AlgoJetShift

/-! Coefficients of p(X+x) as expressions in x. The computation works with
natural exponent vectors and merges equal exponents at each addition.
Only the specification needs an extension field or finitely supported maps. -/

namespace Q476.Algo.LocalCharts

variable {d : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace JetTable

abbrev Term (d : ℕ) (K : Type*) := (Fin d → ℕ) × PolyExpr (Fin d) K

def insertTerm (t : Term d K) : List (Term d K) → List (Term d K)
  | [] => [t]
  | u :: tail =>
      if t.1 = u.1 then (u.1, .add t.2 u.2) :: tail else u :: insertTerm t tail

def addRows (s t : List (Term d K)) : List (Term d K) := s.foldr insertTerm t

def multiply (s t : List (Term d K)) : List (Term d K) :=
  s.foldr (fun u rest => addRows (t.map (fun v => (u.1 + v.1, .mul u.2 v.2))) rest) []

def power (s : List (Term d K)) : ℕ → List (Term d K)
  | 0 => [(0, .const 1)]
  | n + 1 => multiply (power s n) s

def expand : PolyExpr (Fin d) K → List (Term d K)
  | .const a => [(0, .const a)]
  | .var i => [(fun j => if j = i then 1 else 0, .const 1), (0, .var i)]
  | .add p q => addRows (expand p) (expand q)
  | .mul p q => multiply (expand p) (expand q)
  | .pow p n => power (expand p) n

def lookup (a : Fin d → ℕ) : List (Term d K) → PolyExpr (Fin d) K
  | [] => .const 0
  | t :: tail => if t.1 = a then .add t.2 (lookup a tail) else lookup a tail

open MvPolynomial

private theorem exponent_apply (a : Fin d → ℕ) (i : Fin d) :
    Finsupp.equivFunOnFinite.symm a i = a i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply a) i

private theorem exponent_zero :
    Finsupp.equivFunOnFinite.symm (0 : Fin d → ℕ) = 0 := by
  ext j
  simp [exponent_apply]

private theorem exponent_add (a b : Fin d → ℕ) :
    Finsupp.equivFunOnFinite.symm (a + b) =
      Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm b := by
  ext j
  simp [exponent_apply]

private theorem exponent_var (i : Fin d) :
    Finsupp.equivFunOnFinite.symm (fun j => if j = i then 1 else 0) =
      Finsupp.single i (1 : ℕ) := by
  ext j
  simp [exponent_apply, Finsupp.single_apply, eq_comm]

private noncomputable def read (x : Fin d → L) : List (Term d K) → MvPolynomial (Fin d) L
  | [] => 0
  | t :: rest =>
      monomial (Finsupp.equivFunOnFinite.symm t.1) (aeval x t.2.toMv) + read x rest

private theorem read_insert (x : Fin d → L) (u : Term d K) (s : List (Term d K)) :
    read x (insertTerm u s) =
      monomial (Finsupp.equivFunOnFinite.symm u.1) (aeval x u.2.toMv) + read x s := by
  induction s with
  | nil => rfl
  | cons v rest ih =>
      by_cases h : u.1 = v.1
      · rw [insertTerm, ite_eq_left h]
        simp only [read, PolyExpr.toMv, map_add, h, add_assoc]
      · rw [insertTerm, ite_eq_right h, read, ih, read]
        exact add_left_comm _ _ _

private theorem read_add (x : Fin d → L) (s t : List (Term d K)) :
    read x (addRows s t) = read x s + read x t := by
  induction s with
  | nil => simp [addRows, read]
  | cons u rest ih =>
      change read x (insertTerm u (addRows rest t)) = _
      rw [read_insert, ih, read, add_assoc]

private theorem read_row (x : Fin d → L) (u : Term d K) (s : List (Term d K)) :
    read x (s.map (fun v => (u.1 + v.1, PolyExpr.mul u.2 v.2))) =
      monomial (Finsupp.equivFunOnFinite.symm u.1) (aeval x u.2.toMv) * read x s := by
  induction s with
  | nil => simp [read]
  | cons v rest ih =>
      simp only [List.map_cons, read, ih, PolyExpr.toMv, map_mul, mul_add,
        MvPolynomial.monomial_mul_monomial, exponent_add]

private theorem read_multiply (x : Fin d → L) (s t : List (Term d K)) :
    read x (multiply s t) = read x s * read x t := by
  induction s with
  | nil => simp [multiply, read]
  | cons u rest ih =>
      change read x (addRows (t.map (fun v => (u.1 + v.1, .mul u.2 v.2)))
        (multiply rest t)) = _
      rw [read_add, read_row x u t, ih, read, add_mul]

private theorem read_power (x : Fin d → L) (s : List (Term d K)) (n : ℕ) :
    read x (power s n) = read x s ^ n := by
  induction n with
  | zero =>
      simp only [power, read, exponent_zero, add_zero, pow_zero, PolyExpr.toMv, map_one]
      rfl
  | succ n ih => rw [power, read_multiply, ih, pow_succ]

private theorem read_expand (x : Fin d → L) (p : PolyExpr (Fin d) K) :
    read x (expand p) = shift x (MvPolynomial.map (algebraMap K L) p.toMv) := by
  induction p with
  | const c =>
      simp only [expand, read, exponent_zero, add_zero, PolyExpr.toMv, map_C, shift, aeval_C]
      rfl
  | var i =>
      simp only [expand, read, exponent_var, exponent_zero, add_zero, PolyExpr.toMv,
        map_one, map_X, shift, aeval_X]
      rfl
  | add p q hp hq => rw [expand, read_add, hp, hq, PolyExpr.toMv, map_add, map_add]
  | mul p q hp hq => rw [expand, read_multiply, hp, hq, PolyExpr.toMv, map_mul, map_mul]
  | pow p n hp => rw [expand, read_power, hp, PolyExpr.toMv, map_pow, map_pow]

theorem lookup_aeval (s : List (Term d K)) (a : Fin d → ℕ) (x : Fin d → L) :
    aeval x (lookup a s).toMv = (read x s).coeff (Finsupp.equivFunOnFinite.symm a) := by
  induction s with
  | nil => simp [lookup, read, PolyExpr.toMv]
  | cons u rest ih =>
      by_cases h : u.1 = a
      · simp [lookup, read, PolyExpr.toMv, h, ih, MvPolynomial.coeff_monomial]
      · have ne : Finsupp.equivFunOnFinite.symm u.1 ≠ Finsupp.equivFunOnFinite.symm a :=
          fun eq => h (Finsupp.equivFunOnFinite.symm.injective eq)
        simp [lookup, read, h, ih, MvPolynomial.coeff_monomial, ne]

end JetTable

/-- The coefficient of the indicated monomial in the translated polynomial. -/
def jetCoeff (p : PolyExpr (Fin d) K) (a : Fin d → ℕ) : PolyExpr (Fin d) K :=
  JetTable.lookup a (JetTable.expand p)

theorem jetCoeff_aeval (p : PolyExpr (Fin d) K) (a : Fin d → ℕ) (x : Fin d → L) :
    MvPolynomial.aeval x (jetCoeff p a).toMv =
      (shift x (MvPolynomial.map (algebraMap K L) p.toMv)).coeff
        (Finsupp.equivFunOnFinite.symm a) := by
  rw [jetCoeff, JetTable.lookup_aeval, JetTable.read_expand]

end Q476.Algo.LocalCharts
