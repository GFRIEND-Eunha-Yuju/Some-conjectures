import Mathlib

/-! The integral equations for a normalized rank-one matrix in a fixed span. -/

noncomputable section

namespace Q473.Rank

variable {σ ι K : Type} [Fintype σ] [CommRing K]

/-- Linear combinations after mapping the integral matrices to the coefficient ring. -/
def linComb (A : σ → Matrix ι ι ℤ) (x : σ → K) : Matrix ι ι K :=
  Matrix.of fun i j => ∑ s, x s * (A s i j : K)

theorem linComb_apply (A : σ → Matrix ι ι ℤ) (x : σ → K) (i j : ι) :
    linComb A x i j = ∑ s, x s * (A s i j : K) :=
  rfl

theorem linComb_smul_apply (A : σ → Matrix ι ι ℤ) (c : K) (x : σ → K) (i j : ι) :
    linComb A (c • x) i j = c * linComb A x i j := by
  simp only [linComb_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem linComb_smul (A : σ → Matrix ι ι ℤ) (c : K) (x : σ → K) :
    linComb A (c • x) = c • linComb A x := by
  apply Matrix.ext
  intro i j
  exact linComb_smul_apply A c x i j

/-- The rows are indexed by `i, j` and the columns by `k, l`. -/
def minorsVanish (M : Matrix ι ι K) : Prop :=
  ∀ i j k l, M i k * M j l = M i l * M j k

/-- The integral polynomial giving a single entry of the universal combination. -/
def entryPoly (A : σ → Matrix ι ι ℤ) (i j : ι) : MvPolynomial σ ℤ :=
  ∑ s, MvPolynomial.X s * (A s i j : MvPolynomial σ ℤ)

theorem aeval_entryPoly (A : σ → Matrix ι ι ℤ) (x : σ → K) (i j : ι) :
    MvPolynomial.aeval x (entryPoly A i j) = linComb A x i j := by
  simp only [entryPoly, map_sum, map_mul, MvPolynomial.aeval_X, map_intCast, linComb_apply]

/-- The `none` equation normalizes the selected entry. The other equations are minors. -/
def equations (A : σ → Matrix ι ι ℤ) (u v : ι) :
    Option (ι × ι × ι × ι) → MvPolynomial σ ℤ
  | none => entryPoly A u v - 1
  | some (i, j, k, l) =>
      entryPoly A i k * entryPoly A j l - entryPoly A i l * entryPoly A j k

theorem equations_iff (A : σ → Matrix ι ι ℤ) (u v : ι) (x : σ → K) :
    (∀ t, MvPolynomial.aeval x (equations A u v t) = 0) ↔
      linComb A x u v = 1 ∧ minorsVanish (linComb A x) := by
  constructor
  · intro h
    constructor
    · simpa only [equations, map_sub, map_one, aeval_entryPoly, sub_eq_zero] using h none
    · intro i j k l
      simpa only [equations, map_sub, map_mul, aeval_entryPoly, sub_eq_zero]
        using h (some (i, j, k, l))
  · rintro ⟨hentry, hminors⟩ t
    cases t with
    | none =>
      simpa only [equations, map_sub, map_one, aeval_entryPoly, sub_eq_zero] using hentry
    | some q =>
      rcases q with ⟨i, j, k, l⟩
      simpa only [equations, map_sub, map_mul, aeval_entryPoly, sub_eq_zero]
        using hminors i j k l

end Q473.Rank
