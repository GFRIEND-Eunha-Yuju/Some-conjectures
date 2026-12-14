import Q472.PolynomialCase.BinomialSolver
import Q472.Univariate.LeftBranch
import Q472.Univariate.SpectrumInput

/-!
Both shifted spectral branches have support contained in {1}. The empty
support case gives the zero vector, independently of the value assigned
to d(1) off the support. All arithmetic in the decision procedure is over
the original integers and the rationals.
-/

namespace Q472.PolynomialCase.FromBranch

open Q472.Spectrum Q472.Univariate

variable {r : ℕ} {K : Type*} [Field K] [_root_.NumberField K]

theorem zero_start (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ) {N a j : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (hs : L.s = ∅) : (A ^ (N * j + a)).mulVec x = 0 := by
  apply (LeftBranch.cast_eq_zero (K := K) _).mp
  rw [← FieldData.operator_pow_apply (K := K) A (N * j + a) x,
    pow_add, pow_mul, Module.End.mul_apply, L.sum_eq, hs, Finset.sum_empty]

theorem terminates (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ) {N a j : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (hs : L.s = ∅ ∨ L.s = {1}) :
    BinomialSolver.Terminates (A ^ N) ((A ^ (N * j + a)).mulVec x) := by
  rcases hs with he | ho
  · refine ⟨0, ?_⟩
    rw [zero_start A x L he, Matrix.mulVec_zero]
  · exact ⟨L.d 1, (LeftBranch.chain A x L ho).2⟩

def run (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)
    (hs : L.s = ∅ ∨ L.s = {1}) (ht : R.s = ∅ ∨ R.s = {1}) : Bool :=
  BinomialSolver.run (A ^ N) (B ^ M) ((A ^ (N * j + a)).mulVec x)
    ((B ^ (M * k + b)).mulVec y) (terminates A x L hs) (terminates B y R ht)

theorem correctness (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)
    (hs : L.s = ∅ ∨ L.s = {1}) (ht : R.s = ∅ ∨ R.s = {1}) :
    run A B x y L R hs ht = true ↔
      ∃ n m : ℕ, (A ^ (N * (n + j) + a)).mulVec x =
        (B ^ (M * (m + k) + b)).mulVec y := by
  rw [run, BinomialSolver.run_iff]
  simp only [SpectrumInput.shift A x N a j, SpectrumInput.shift B y M b k]

theorem support_cases (s : Finset K) (h : ∀ u ∈ s, u = 1) :
    s = ∅ ∨ s = {1} := by
  rcases s.eq_empty_or_nonempty with he | ⟨u, hu⟩
  · exact Or.inl he
  · right
    have h1 : (1 : K) ∈ s := (h u hu) ▸ hu
    ext v
    rw [Finset.mem_singleton]
    exact ⟨h v, fun hv => hv.symm ▸ h1⟩

end Q472.PolynomialCase.FromBranch
