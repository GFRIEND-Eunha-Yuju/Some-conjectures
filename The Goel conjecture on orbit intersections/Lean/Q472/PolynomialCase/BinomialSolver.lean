import Q472.PolynomialCase.BinomialDegree
import Q472.PolynomialCase.Reduction
import Q472.Univariate.Chain

/-!
Two integer matrix orbits whose starting vectors are killed by powers
of their respective first differences. The algorithm finds the first
vanishing positive difference on each side. It then evaluates both
polynomial trajectories in the binomial basis over the rationals.
-/

namespace Q472.PolynomialCase.BinomialSolver

open Q472.Univariate

variable {r D E : ℕ}

def weights (c : Fin (D + 1) → Fin r → ℚ)
    (hc : 1 ≤ D → LinearIndependent ℚ c) : Fin r → ℚ :=
  if h : 1 ≤ D then ReaderSearch.search c ⟨1, Nat.lt_succ_of_le h⟩ (hc h)
  else fun _ => 0

theorem representative (c : Fin (D + 1) → Fin r → ℚ)
    (hc : 1 ≤ D → LinearIndependent ℚ c) (n : ℕ) :
    ∃ i : ℕ, Binomial.eval c i = Binomial.eval c n ∧
      Residual.read (weights c hc) (Binomial.eval c i) = (i : ℚ) := by
  by_cases h : 1 ≤ D
  · refine ⟨n, rfl, ?_⟩
    rw [weights, dif_pos h]
    exact Binomial.read_eval c h (hc h) (n : ℚ)
  · have hD : D = 0 := by omega
    subst D
    refine ⟨0, ?_, ?_⟩
    · funext j
      simp [Binomial.eval]
    · simp [weights, Residual.read]

def solve (c : Fin (D + 1) → Fin r → ℚ) (d : Fin (E + 1) → Fin r → ℚ)
    (hc : 1 ≤ D → LinearIndependent ℚ c) (hd : 1 ≤ E → LinearIndependent ℚ d) : Bool :=
  Reduction.run (Binomial.eval c) (Binomial.eval d)
    (fun t => Residual.read (weights d hd) (Binomial.eval c t))
    (fun t => Residual.read (weights c hc) (Binomial.eval d t)) D E

theorem solve_iff (c : Fin (D + 1) → Fin r → ℚ) (d : Fin (E + 1) → Fin r → ℚ)
    (hc : 1 ≤ D → LinearIndependent ℚ c) (hd : 1 ≤ E → LinearIndependent ℚ d) :
    solve c d hc hd = true ↔ ∃ n m : ℕ, Binomial.eval c n = Binomial.eval d m := by
  refine Reduction.run_iff (Binomial.eval c) (Binomial.eval d)
    (fun t => Residual.read (weights d hd) (Binomial.eval c t))
    (fun t => Residual.read (weights c hc) (Binomial.eval d t)) D E
    (BinomialDegree.degree c) (BinomialDegree.degree d)
    (Composition.readout (P := Binomial.eval c) (BinomialDegree.degree c) (weights d hd))
    (Composition.readout (P := Binomial.eval d) (BinomialDegree.degree d) (weights c hc)) ?_
  intro n m he
  obtain ⟨i, hi, hri⟩ := representative c hc n
  obtain ⟨j, hj, hrj⟩ := representative d hd m
  have hij : Binomial.eval c i = Binomial.eval d j := hi.trans (he.trans hj.symm)
  exact ⟨i, j, hij, (congrArg (Residual.read (weights d hd)) hij).trans hrj,
    (congrArg (Residual.read (weights c hc)) hij.symm).trans hri⟩

/-- The integer test in Nat.find uses only matrix operations and equality. -/
def Terminates (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ) : Prop :=
  ∃ d : ℕ, ((A - 1) ^ (d + 1)).mulVec x = 0

def degree (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (h : Terminates A x) : ℕ :=
  Nat.find (show ∃ d : ℕ, ((A - 1) ^ (d + 1)).mulVec x = 0 from h)

theorem next_zero (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (h : Terminates A x) : ((A - 1) ^ (degree A x h + 1)).mulVec x = 0 :=
  Nat.find_spec (show ∃ d : ℕ, ((A - 1) ^ (d + 1)).mulVec x = 0 from h)

theorem independent (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (h : Terminates A x) (hpos : 1 ≤ degree A x h) :
    LinearIndependent ℚ (Chain.vectors A x (degree A x h)) := by
  refine Chain.linearIndependent_vectors A x _ ?_ (next_zero A x h)
  intro hz
  have hprev : ((A - 1) ^ (degree A x h - 1 + 1)).mulVec x = 0 := by
    rw [Nat.sub_add_cancel hpos]
    exact hz
  have hmin : degree A x h ≤ degree A x h - 1 :=
    Nat.find_min' (show ∃ d : ℕ, ((A - 1) ^ (d + 1)).mulVec x = 0 from h) hprev
  omega

def run (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    (hx : Terminates A x) (hy : Terminates B y) : Bool :=
  solve (Chain.vectors A x (degree A x hx)) (Chain.vectors B y (degree B y hy))
    (independent A x hx) (independent B y hy)

theorem vector_eq (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (h : Terminates A x) (n : ℕ) :
    Binomial.eval (Chain.vectors A x (degree A x h)) n =
      Integral.vectorQ ((A ^ n).mulVec x) := by
  rw [Binomial.eval_nat, Chain.pow_mulVec_eq_sum A x _ (next_zero A x h)]

theorem run_iff (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    (hx : Terminates A x) (hy : Terminates B y) :
    run A B x y hx hy = true ↔ ∃ n m : ℕ, (A ^ n).mulVec x = (B ^ m).mulVec y := by
  rw [run, solve_iff]
  simp only [vector_eq A x hx, vector_eq B y hy, Integral.vectorQ_injective.eq_iff]

end Q472.PolynomialCase.BinomialSolver
