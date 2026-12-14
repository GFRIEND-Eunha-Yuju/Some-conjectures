import Mathlib

/-!
Sparse terms for multivariate polynomials. The finite exponent vectors and
coefficients are the only data at runtime. Polynomials can have repeated
terms and zero coefficients. Equality checks the coefficients at all
exponents occurring in either list.
-/
namespace Q472.Abelian.PolyRing

abbrev Raw (K : Type*) (d : ℕ) := List ((Fin d → ℕ) × K)

namespace Raw
variable {K : Type*} [Field K] {d : ℕ}

noncomputable def exponent : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) :=
  Finsupp.equivFunOnFinite.symm

theorem exponent_apply (v : Fin d → ℕ) (i : Fin d) : exponent v i = v i := rfl

theorem exponent_add (v w : Fin d → ℕ) :
    exponent (v + w) = exponent v + exponent w := by
  ext i
  rfl

theorem exponent_zero : exponent (0 : Fin d → ℕ) = 0 := by
  ext i
  rfl

noncomputable def value : Raw K d → MvPolynomial (Fin d) K
  | [] => 0
  | (m, a) :: p => MvPolynomial.monomial (exponent m) a + value p

theorem value_append (p q : Raw K d) : value (p ++ q) = value p + value q := by
  induction p with
  | nil => simp [value]
  | cons t p ih =>
    rcases t with ⟨m, a⟩
    simp only [List.cons_append, value, ih, add_assoc]

theorem surjective : Function.Surjective (value (K := K) (d := d)) := by
  intro f
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    refine ⟨[(exponent.symm m, a)], ?_⟩
    rw [value, value, Equiv.apply_symm_apply, add_zero]
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u ++ v, value_append u v⟩

def constant (a : K) : Raw K d := [(0, a)]

theorem value_constant (a : K) :
    value (constant a : Raw K d) = MvPolynomial.C a := by
  rw [constant, value, value, add_zero, exponent_zero, MvPolynomial.C_apply]

def multiplyTerm (m : Fin d → ℕ) (a : K) (q : Raw K d) : Raw K d :=
  q.map fun t => (m + t.1, a * t.2)

theorem value_multiplyTerm (m : Fin d → ℕ) (a : K) (q : Raw K d) :
    value (multiplyTerm m a q) = MvPolynomial.monomial (exponent m) a * value q := by
  unfold multiplyTerm
  induction q with
  | nil => simp [value]
  | cons t q ih =>
    rcases t with ⟨e, b⟩
    simp only [List.map_cons, value, ih, mul_add, MvPolynomial.monomial_mul_monomial,
      exponent_add]

def multiply (p q : Raw K d) : Raw K d :=
  p.flatMap fun t => multiplyTerm t.1 t.2 q

theorem value_multiply (p q : Raw K d) :
    value (multiply p q) = value p * value q := by
  unfold multiply
  induction p with
  | nil => simp [value]
  | cons t p ih =>
    rcases t with ⟨m, a⟩
    simp only [List.flatMap_cons, value_append, value_multiplyTerm, value, ih, add_mul]

def coefficient (m : Fin d → ℕ) : Raw K d → K
  | [] => 0
  | (e, a) :: p => (if e = m then a else 0) + coefficient m p

theorem coeff_value (p : Raw K d) (m : Fin d → ℕ) :
    (value p).coeff (exponent m) = coefficient m p := by
  induction p with
  | nil => simp [value, coefficient]
  | cons t p ih =>
    rcases t with ⟨e, a⟩
    rw [value, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ih, coefficient]
    simp only [exponent.injective.eq_iff]

theorem outside (p : Raw K d) (m : Fin d → ℕ) (h : m ∉ p.map Prod.fst) :
    coefficient m p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e, a⟩
    have he : e ≠ m := by
      intro hem
      exact h (List.mem_map.mpr ⟨(e, a), by simp, hem⟩)
    have hp : m ∉ p.map Prod.fst := by
      intro hin
      exact h (List.mem_cons_of_mem _ hin)
    simp [coefficient, he, ih hp]

def same [DecidableEq K] (p q : Raw K d) : Bool :=
  (p.map Prod.fst ++ q.map Prod.fst).all fun m =>
    decide (coefficient m p = coefficient m q)

theorem same_iff [DecidableEq K] (p q : Raw K d) :
    same p q = true ↔ value p = value q := by
  simp only [same, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro e
    obtain ⟨m, rfl⟩ := exponent.surjective e
    rw [coeff_value, coeff_value]
    by_cases hp : m ∈ p.map Prod.fst
    · exact h m (List.mem_append.mpr (.inl hp))
    by_cases hq : m ∈ q.map Prod.fst
    · exact h m (List.mem_append.mpr (.inr hq))
    rw [outside p m hp, outside q m hq]
  · intro he m _
    rw [← coeff_value, ← coeff_value, he]

end Raw
end Q472.Abelian.PolyRing
