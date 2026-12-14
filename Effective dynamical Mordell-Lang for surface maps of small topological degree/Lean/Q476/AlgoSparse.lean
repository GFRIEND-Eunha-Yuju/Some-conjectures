import Q476.AlgoEquations

/-!
Executable sparse expansion of certificate polynomials.

Planning, 2026-12-13 19:56:19–20:01:48 UTC. Direct expansion of powers
duplicates many monomials. Merge matching exponent vectors as soon as two
tables are added, including inside products and powers. Store vectors as
functions on the finite variable type, so equality and pointwise addition
are executable. Filter zero coefficients at the end. The semantic check
proves that every coefficient and the entire support agree with toMv.
-/

namespace Q476.Algo.PolyExpr

universe u v
variable {σ : Type u} {R : Type v} [Fintype σ] [CommSemiring R]

private def exponent : (σ → ℕ) ↪ (σ →₀ ℕ) where
  toFun d := ⟨Finset.univ.filter (fun i => d i ≠ 0), d, by intro i; simp⟩
  inj' := by
    intro d e h
    funext i
    exact congrArg (fun f : σ →₀ ℕ => f i) h

private theorem exponent_apply (d : σ → ℕ) (i : σ) : exponent d i = d i := rfl

private theorem exponent_zero : exponent (0 : σ → ℕ) = 0 := by
  ext i
  simp [exponent_apply]

private theorem exponent_add (d e : σ → ℕ) :
    exponent (d + e) = exponent d + exponent e := by
  ext i
  simp [exponent_apply]

variable [DecidableEq σ]

private theorem exponent_var (i : σ) :
    exponent (fun j => if j = i then 1 else 0) = Finsupp.single i 1 := by
  ext j
  simp [exponent_apply, Finsupp.single_apply, eq_comm]

private def mergeTerm (x : (σ → ℕ) × R) :
    List ((σ → ℕ) × R) → List ((σ → ℕ) × R)
  | [] => [x]
  | y :: ys => if x.1 = y.1 then (y.1, x.2 + y.2) :: ys else y :: mergeTerm x ys

private def addTerms (xs ys : List ((σ → ℕ) × R)) : List ((σ → ℕ) × R) :=
  xs.foldr mergeTerm ys

private def mulTerms (xs ys : List ((σ → ℕ) × R)) : List ((σ → ℕ) × R) :=
  xs.foldr (fun x acc =>
    addTerms (ys.map (fun y => (x.1 + y.1, x.2 * y.2))) acc) []

private def powTerms (xs : List ((σ → ℕ) × R)) : ℕ → List ((σ → ℕ) × R)
  | 0 => [(0, 1)]
  | n + 1 => mulTerms (powTerms xs n) xs

private def expand : PolyExpr σ R → List ((σ → ℕ) × R)
  | .const a => [(0, a)]
  | .var i => [((fun j => if j = i then 1 else 0), 1)]
  | .add p q => addTerms (expand p) (expand q)
  | .mul p q => mulTerms (expand p) (expand q)
  | .pow p n => powTerms (expand p) n

private noncomputable def decode : List ((σ → ℕ) × R) → MvPolynomial σ R
  | [] => 0
  | x :: xs => MvPolynomial.monomial (exponent x.1) x.2 + decode xs

private theorem decode_mergeTerm (x : (σ → ℕ) × R) (ys : List ((σ → ℕ) × R)) :
    decode (mergeTerm x ys) = MvPolynomial.monomial (exponent x.1) x.2 + decode ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x.1 = y.1
    · simp [mergeTerm, decode, h, map_add, add_assoc]
    · simp only [mergeTerm, ite_eq_right h, decode, ih]
      exact add_left_comm _ _ _

private theorem decode_addTerms (xs ys : List ((σ → ℕ) × R)) :
    decode (addTerms xs ys) = decode xs + decode ys := by
  induction xs with
  | nil => simp [addTerms, decode]
  | cons x xs ih =>
    change decode (mergeTerm x (addTerms xs ys)) = _
    rw [decode_mergeTerm, ih, decode, add_assoc]

private theorem decode_row (x : (σ → ℕ) × R) (ys : List ((σ → ℕ) × R)) :
    decode (ys.map (fun y => (x.1 + y.1, x.2 * y.2))) =
      MvPolynomial.monomial (exponent x.1) x.2 * decode ys := by
  induction ys with
  | nil => simp [decode]
  | cons y ys ih =>
    simp only [List.map_cons, decode, ih, mul_add, MvPolynomial.monomial_mul_monomial,
      exponent_add]

private theorem decode_mulTerms (xs ys : List ((σ → ℕ) × R)) :
    decode (mulTerms xs ys) = decode xs * decode ys := by
  induction xs with
  | nil => simp [mulTerms, decode]
  | cons x xs ih =>
    change decode (addTerms (ys.map (fun y => (x.1 + y.1, x.2 * y.2))) (mulTerms xs ys)) = _
    rw [decode_addTerms, decode_row x ys, ih, decode, add_mul]

private theorem decode_powTerms (xs : List ((σ → ℕ) × R)) (n : ℕ) :
    decode (powTerms xs n) = decode xs ^ n := by
  induction n with
  | zero =>
    simp only [powTerms, decode, exponent_zero, add_zero, pow_zero]
    rfl
  | succ n ih => rw [powTerms, decode_mulTerms, ih, pow_succ]

private theorem decode_expand (p : PolyExpr σ R) : decode (expand p) = p.toMv := by
  induction p with
  | const a =>
    simp only [expand, decode, exponent_zero, add_zero, toMv]
    rfl
  | var i =>
    simp only [expand, decode, exponent_var, add_zero, toMv]
    rfl
  | add p q hp hq => rw [expand, decode_addTerms, hp, hq, toMv]
  | mul p q hp hq => rw [expand, decode_mulTerms, hp, hq, toMv]
  | pow p n hp => rw [expand, decode_powTerms, hp, toMv]

private def lookupCoeff (d : σ → ℕ) : List ((σ → ℕ) × R) → R
  | [] => 0
  | x :: xs => (if x.1 = d then x.2 else 0) + lookupCoeff d xs

private theorem lookupCoeff_eq (d : σ → ℕ) (xs : List ((σ → ℕ) × R)) :
    lookupCoeff d xs = (decode xs).coeff (exponent d) := by
  classical
  induction xs with
  | nil => simp [lookupCoeff, decode]
  | cons x xs ih =>
    by_cases h : x.1 = d
    · simp [lookupCoeff, decode, ih, MvPolynomial.coeff_monomial, h]
    · have h' : exponent x.1 ≠ exponent d := fun he => h (exponent.injective he)
      simp [lookupCoeff, decode, ih, MvPolynomial.coeff_monomial, h, h']

omit [DecidableEq σ] in
private theorem lookupCoeff_not_mem (d : σ → ℕ) (xs : List ((σ → ℕ) × R))
    (h : d ∉ xs.map Prod.fst) : lookupCoeff d xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [lookupCoeff, Ne.symm h.1, ih h.2]

/-- Coefficient lookup in the expanded polynomial. -/
def coeff (p : PolyExpr σ R) (d : σ →₀ ℕ) : R := lookupCoeff (fun i => d i) (expand p)

theorem coeff_eq (p : PolyExpr σ R) (d : σ →₀ ℕ) : p.coeff d = p.toMv.coeff d := by
  have h : exponent (fun i => d i) = d := by ext i; rfl
  rw [coeff, lookupCoeff_eq, decode_expand, h]

variable [DecidableEq R]

/-- The finite set of distinct multi-indices whose merged coefficient is nonzero. -/
def support (p : PolyExpr σ R) : Finset (σ →₀ ℕ) :=
  let xs := expand p
  ((xs.map Prod.fst).toFinset.filter (fun d => lookupCoeff d xs ≠ 0)).map exponent

theorem support_eq (p : PolyExpr σ R) : p.support = p.toMv.support := by
  ext d
  simp only [support, Finset.mem_map, Finset.mem_filter, List.mem_toFinset,
    MvPolynomial.mem_support_iff, ← coeff_eq]
  constructor
  · rintro ⟨e, ⟨_, hn⟩, rfl⟩
    exact hn
  · intro hn
    refine ⟨(fun i => d i), ⟨?_, hn⟩, ?_⟩
    · by_contra h
      exact hn (lookupCoeff_not_mem _ _ h)
    · ext i
      rfl

/-- One entry per distinct nonzero monomial, including the empty table for zero. -/
def coeffTable (p : PolyExpr σ R) : Finset ((σ →₀ ℕ) × R) :=
  p.support.map ⟨fun d => (d, p.coeff d), fun _ _ h => congrArg Prod.fst h⟩

theorem mem_coeffTable (p : PolyExpr σ R) (d : σ →₀ ℕ) (a : R) :
    (d, a) ∈ p.coeffTable ↔ d ∈ p.toMv.support ∧ p.toMv.coeff d = a := by
  simp [coeffTable, Finset.mem_map, coeff_eq, support_eq]

end Q476.Algo.PolyExpr
