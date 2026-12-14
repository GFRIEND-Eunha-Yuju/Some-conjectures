import Q472.Univariate.Search

/-!
Executable exponential polynomials. Each list entry carries a unit and
the ascending coefficients of its polynomial. Labels in the mathematical
series are positions, so repeated bases and zero terms are allowed.
-/

namespace Q472.Univariate.EffectiveSeries

variable {K : Type*} [Field K]

def evalPoly (p : List K) (t : K) : K :=
  match p with
  | [] => 0
  | a :: q => a + t * evalPoly q t

@[simp] theorem evalPoly_nil (t : K) : evalPoly [] t = 0 := rfl

@[simp] theorem evalPoly_cons (a : K) (p : List K) (t : K) :
    evalPoly (a :: p) t = a + t * evalPoly p t := rfl

def eval (x : List (Kˣ × List K)) (n : ℕ) : K :=
  match x with
  | [] => 0
  | z :: y => evalPoly z.2 (n : K) * (z.1 : K) ^ n + eval y n

@[simp] theorem eval_nil (n : ℕ) : eval (K := K) [] n = 0 := rfl

@[simp] theorem eval_cons (u : Kˣ) (p : List K) (x : List (Kˣ × List K)) (n : ℕ) :
    eval ((u, p) :: x) n = evalPoly p (n : K) * (u : K) ^ n + eval x n := rfl

/-- The largest possible exponent, allowing trailing zero coefficients. -/
def degree (x : List (Kˣ × List K)) : ℕ :=
  match x with
  | [] => 0
  | z :: y => max (z.2.length - 1) (degree y)

def bases (x : List (Kˣ × List K)) : List Kˣ := x.map Prod.fst

/-- Missing entries have base one and the empty coefficient list. -/
def coeff (x : List (Kˣ × List K)) (i k : ℕ) : K :=
  (((x[i]?).getD (1, [])).2[k]?).getD 0

noncomputable def poly (p : List K) : Polynomial K :=
  match p with
  | [] => 0
  | a :: q => Polynomial.C a + Polynomial.X * poly q

theorem poly_eval (p : List K) (t : K) : (poly p).eval t = evalPoly p t := by
  induction p with
  | nil => simp [poly]
  | cons a p ih => simp [poly, ih]

theorem poly_coeff (p : List K) (k : ℕ) : (poly p).coeff k = (p[k]?).getD 0 := by
  induction p generalizing k with
  | nil => simp [poly]
  | cons a p ih =>
    cases k with
    | zero => simp [poly]
    | succ k => simp [poly, Polynomial.coeff_X_mul, ih]

theorem poly_degree (p : List K) : (poly p).natDegree ≤ p.length - 1 := by
  induction p with
  | nil => simp [poly]
  | cons a p ih =>
    cases p with
    | nil => simp [poly]
    | cons b q =>
      rw [poly]
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X]
        simp only [List.length_cons] at ih ⊢
        omega

noncomputable abbrev xs (x : List (Kˣ × List K)) : Search.Series K where
  ι := ℕ
  s := Finset.range x.length
  a i := ((x[i]?).getD (1, [])).1
  p i := poly ((x[i]?).getD (1, [])).2

variable (x : List (Kˣ × List K))

theorem xs_s : (xs x).s = Finset.range x.length := rfl

theorem xs_a (i : ℕ) : (xs x).a i = ((x[i]?).getD (1, [])).1 := rfl

theorem xs_p (i : ℕ) : (xs x).p i = poly ((x[i]?).getD (1, [])).2 := rfl

theorem bases_eq : bases x = (List.range x.length).map (xs x).a := by
  apply List.ext_getElem
  · simp [bases]
  · intro i hi _
    have hi' : i < x.length := by simpa [bases] using hi
    simp [bases, List.getElem?_eq_getElem hi']

theorem coeff_eq (i k : ℕ) : coeff x i k = ((xs x).p i).coeff k :=
  (poly_coeff ((x[i]?).getD (1, [])).2 k).symm

private theorem length_le (i : ℕ) : ((x[i]?).getD (1, [])).2.length - 1 ≤ degree x := by
  induction x generalizing i with
  | nil => simp [degree]
  | cons z y ih =>
    cases i with
    | zero => exact le_max_left (z.2.length - 1) (degree y)
    | succ i =>
      simp only [List.getElem?_cons_succ, degree]
      exact (ih i).trans (le_max_right _ _)

theorem natDegree_le (i : ℕ) (_hi : i ∈ (xs x).s) : ((xs x).p i).natDegree ≤ degree x :=
  (poly_degree _).trans (length_le x i)

theorem value_eq (n : ℕ) : (xs x).value n = eval x n := by
  induction x with
  | nil => simp [Search.Series.value, xs]
  | cons z y ih =>
    simp only [Search.Series.value, xs] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ih]
    obtain ⟨u, p⟩ := z
    simp only [poly_eval, eval_cons]
    exact add_comm _ _

end Q472.Univariate.EffectiveSeries
