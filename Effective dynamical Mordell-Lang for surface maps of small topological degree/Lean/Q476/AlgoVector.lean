import Q476.AlgoEquations
import Q476.GeomPointwise

/-! Finite polynomial vector certificates. The degree and coefficient tests
depend on the input forms alone. A point may use any member of a valid family. -/

namespace Q476.Algo.VectorCert

open NumberField

abbrev Vars (n d : ℕ) := Sigma (fun _ : Fin n => Fin d) ⊕ Fin d
abbrev Form (K : Type*) (n d : ℕ) := Fin d → PolyExpr (Vars n d) K

variable {K : Type*} [Field K] {n d : ℕ}

def value (p : Form K n d) (x : Fin n → Fin d → K) (y : Fin d → K) (j : Fin d) : K :=
  (p j).value (GeomLocal.coordinates (D := fun _ : Fin n => Fin d) x y)

theorem value_eq_eval (p : Form K n d) (x : Fin n → Fin d → K) (y : Fin d → K)
    (j : Fin d) :
    value p x y j = MvPolynomial.eval
      (GeomLocal.coordinates (D := fun _ : Fin n => Fin d) x y) (p j).toMv :=
  PolyExpr.value_eq_eval _ _

def Works (p : Form K n d) (x : Fin n → Fin d → K) (y : Fin d → K) (m e : ℕ) : Prop :=
  value p x y ≠ 0 ∧ ∀ i j,
    value p x y i * y j ^ (m * (e+1)) = value p x y j * y i ^ (m * (e+1))

section Tests

variable [DecidableEq K]

/-- Cache both tables for the quadratic number of cross products. -/
def check (p : Form K n d) (x : Fin n → Fin d → K) (y : Fin d → K) (m e : ℕ) : Bool :=
  let values := Vector.ofFn (value p x y)
  let powers := Vector.ofFn (fun i => y i ^ (m * (e+1)))
  decide ((fun i => values.get i) ≠ (0 : Fin d → K) ∧
    ∀ i j, values.get i * powers.get j = values.get j * powers.get i)

theorem check_iff (p : Form K n d) (x : Fin n → Fin d → K) (y : Fin d → K) (m e : ℕ) :
    check p x y m e = true ↔ Works p x y m e := by
  simp [check, Works]

def family (ps : List (Form K n d)) (x : Fin n → Fin d → K) (y : Fin d → K)
    (m e : ℕ) : Bool :=
  ps.any fun p => check p x y m e

theorem family_iff (ps : List (Form K n d)) (x : Fin n → Fin d → K) (y : Fin d → K)
    (m e : ℕ) :
    family ps x y m e = true ↔ ∃ p ∈ ps, Works p x y m e := by
  simp [family, List.any_eq_true, check_iff]

end Tests

variable [NumberField K]

def ValidEntry (p : PolyExpr (Vars n d) K) (c : Fin n → ℕ) (m : ℕ) (A : ℝ) : Prop :=
  GeomLocal.HasDegrees (D := fun _ : Fin n => Fin d) p.toMv m c ∧
  (∀ a ∈ p.toMv.support, IsIntegral ℤ (p.toMv.coeff a)) ∧
  ∀ v : InfinitePlace K, (∑ a ∈ p.toMv.support, v (p.toMv.coeff a)) ≤ A

def Valid (ps : List (Form K n d)) (c : Fin n → ℕ) (m : ℕ) (A : ℝ) : Prop :=
  ∀ p ∈ ps, ∀ j, ValidEntry (p j) c m A

/-- The entry checker is supplied by the arithmetic part of the certificate. -/
def validate (test : PolyExpr (Vars n d) K → Bool) (ps : List (Form K n d)) : Bool :=
  ps.all fun p => (List.finRange d).all fun j => test (p j)

theorem validate_iff (test : PolyExpr (Vars n d) K → Bool) (ps : List (Form K n d)) :
    validate test ps = true ↔ ∀ p ∈ ps, ∀ j, test (p j) = true := by
  simp [validate, List.all_eq_true]

variable {ps : List (Form K n d)} {c : Fin n → ℕ} {m e : ℕ} {A : ℝ}
  {x : Fin n → Fin d → K} {y : Fin d → K}

theorem valid_of_check {test : PolyExpr (Vars n d) K → Bool}
    (sound : ∀ q, test q = true → ValidEntry q c m A)
    (tested : validate test ps = true) : Valid ps c m A :=
  fun p hp j => sound (p j) ((validate_iff test ps).mp tested p hp j)

theorem witness_of_works (h : Valid ps c m A) (ok : ∃ p ∈ ps, Works p x y m e) :
    GeomPointwise.Witness x y c m e A := by
  obtain ⟨p, hp, hn, cross⟩ := ok
  exact ⟨fun j => (p j).toMv, value p x y, hn, value_eq_eval p x y,
    fun j => (h p hp j).1, fun j => (h p hp j).2.1,
    fun v j => (h p hp j).2.2 v, cross⟩

theorem witness [DecidableEq K] (h : Valid ps c m A) (ok : family ps x y m e = true) :
    GeomPointwise.Witness x y c m e A :=
  witness_of_works h ((family_iff ps x y m e).mp ok)

end Q476.Algo.VectorCert
