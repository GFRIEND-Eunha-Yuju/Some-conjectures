import Q472.Univariate.EffectiveSeries

/-!
Executable operations for polynomial substitution in the mixed-orbit residual.
Coefficients are in ascending order. Equal bases may occur repeatedly, so these
operations require only field arithmetic and no equality test on the field.
-/

namespace Q472.Univariate.EffectiveSeries

variable {K : Type*} [Field K]

def coeffAdd : List K → List K → List K
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: coeffAdd p q

theorem evalPoly_coeffAdd (p q : List K) (t : K) :
    evalPoly (coeffAdd p q) t = evalPoly p t + evalPoly q t := by
  induction p generalizing q with
  | nil => simp [coeffAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [coeffAdd]
    | cons b q =>
      simp only [coeffAdd, evalPoly_cons, ih]
      ring

def coeffScale (a : K) : List K → List K
  | [] => []
  | b :: q => (a * b) :: coeffScale a q

theorem evalPoly_coeffScale (a : K) (q : List K) (t : K) :
    evalPoly (coeffScale a q) t = a * evalPoly q t := by
  induction q with
  | nil => simp [coeffScale]
  | cons b q ih =>
    simp only [coeffScale, evalPoly_cons, ih]
    ring

/-- Convolution by the identity $(a + T p) q = a q + T (p q)$. -/
def coeffMul : List K → List K → List K
  | [], _ => []
  | a :: p, q => coeffAdd (coeffScale a q) (0 :: coeffMul p q)

theorem evalPoly_coeffMul (p q : List K) (t : K) :
    evalPoly (coeffMul p q) t = evalPoly p t * evalPoly q t := by
  induction p with
  | nil => simp [coeffMul]
  | cons a p ih =>
    simp only [coeffMul, evalPoly_coeffAdd, evalPoly_coeffScale, evalPoly_cons, ih]
    ring

/-- Concatenation implements pointwise addition. -/
@[simp] theorem eval_append (x y : List (Kˣ × List K)) (n : ℕ) :
    eval (x ++ y) n = eval x n + eval y n := by
  induction x with
  | nil => simp
  | cons z x ih =>
    rcases z with ⟨u, p⟩
    simp only [List.cons_append, eval_cons, ih, add_assoc]

def const (a : K) : List (Kˣ × List K) := [(1, [a])]

@[simp] theorem eval_const (a : K) (n : ℕ) : eval (const a) n = a := by
  simp [const]

def mulTerm (u : Kˣ) (p : List K) : List (Kˣ × List K) → List (Kˣ × List K)
  | [] => []
  | (v, q) :: y => (u * v, coeffMul p q) :: mulTerm u p y

theorem eval_mulTerm (u : Kˣ) (p : List K) (y : List (Kˣ × List K)) (n : ℕ) :
    eval (mulTerm u p y) n = evalPoly p (n : K) * (u : K) ^ n * eval y n := by
  induction y with
  | nil => simp [mulTerm]
  | cons z y ih =>
    rcases z with ⟨v, q⟩
    rw [mulTerm, eval_cons, evalPoly_coeffMul, Units.val_mul, mul_pow, ih, eval_cons]
    ring

def mul : List (Kˣ × List K) → List (Kˣ × List K) → List (Kˣ × List K)
  | [], _ => []
  | (u, p) :: x, y => mulTerm u p y ++ mul x y

@[simp] theorem eval_mul (x y : List (Kˣ × List K)) (n : ℕ) :
    eval (mul x y) n = eval x n * eval y n := by
  induction x with
  | nil => simp [mul]
  | cons z x ih =>
    rcases z with ⟨u, p⟩
    rw [mul, eval_append, eval_mulTerm, ih, eval_cons, add_mul]

/-- Horner evaluation with values in the ring of exponential polynomial sequences. -/
def comp : List K → List (Kˣ × List K) → List (Kˣ × List K)
  | [], _ => []
  | a :: p, x => const a ++ mul x (comp p x)

@[simp] theorem eval_comp (p : List K) (x : List (Kˣ × List K)) (n : ℕ) :
    eval (comp p x) n = evalPoly p (eval x n) := by
  induction p with
  | nil => simp [comp]
  | cons a p ih => rw [comp, eval_append, eval_const, eval_mul, ih, evalPoly_cons]

end Q472.Univariate.EffectiveSeries
