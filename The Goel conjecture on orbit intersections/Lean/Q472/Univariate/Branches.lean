import Q472.Univariate.SpectrumInput
import Q472.Univariate.Chain
import Q472.Univariate.Binomial
import Q472.Univariate.LeftBranch

/-!
The two input matrices act on the same lattice. Their powers and shifts
may be different. The computer uses the binomial basis on the polynomial
side. It does not evaluate algebraic eigenvalues in its search loop.
-/
namespace Q472.Univariate.Branches

open Q472.Spectrum

variable {r : ℕ}

def run (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (D : ℕ) (hd : 1 ≤ D)
    (hlast : ((A - 1) ^ D).mulVec x ≠ 0) (hnext : ((A - 1) ^ (D+1)).mulVec x = 0)
    (B : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) (period limit : ℕ) : Bool :=
  Probe.run B y (Binomial.eval (Chain.vectors A x D))
    (ReaderSearch.search (Chain.vectors A x D) ⟨1, Nat.lt_succ_of_le hd⟩
      (Chain.linearIndependent_vectors A x D hlast hnext)) period limit

variable {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K]

theorem chain_correct
    (hh : Arithmetic.ProjectiveInput (Q472.Arithmetic.FinitePlaces.standard K))
    (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (D : ℕ) (hd : 1 ≤ D)
    (hlast : ((A - 1) ^ D).mulVec x ≠ 0) (hnext : ((A - 1) ^ (D+1)).mulVec x = 0)
    (B : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) {M b k : ℕ}
    (R : Branch.Data (FieldData.operator (K := K) B) (fun j => (y j : K)) M b k)
    (hsep : Branch.Separated R.s) (i : ↥R.s) (hi : i.val ≠ 1)
    (F : ℕ) (hF : Module.finrank ℚ K ≤ F) :
    ∃ cutoff : ℕ, ∀ limit ≥ cutoff,
      (run A x D hd hlast hnext (B ^ M) ((B ^ (M*k+b)).mulVec y)
        (Period.degreePeriod F) limit = true ↔
        ∃ m n : ℕ, (A ^ n).mulVec x = (B ^ (M*(m+k)+b)).mulVec y) := by
  have hlin := Chain.linearIndependent_vectors A x D hlast hnext
  have hr (t : ℚ) : Residual.read
      (ReaderSearch.search (Chain.vectors A x D) ⟨1, Nat.lt_succ_of_le hd⟩ hlin)
      (Residual.eval (Binomial.poly (Chain.vectors A x D)) t) = t := by
    rw [← Binomial.eval_eq]
    exact Binomial.read_eval (Chain.vectors A x D) hd hlin t
  obtain ⟨_, E, L, C, _, hs⟩ := Tail.from_expansion hh (B ^ M) ((B ^ (M*k+b)).mulVec y)
    (Binomial.poly (Chain.vectors A x D)) _ hr (Finset.univ : Finset ↥R.s)
    R.base (fun j l => R.poly l j) (SpectrumInput.hex R)
    (SpectrumInput.project R i) (R.base i) (R.base_infinite hsep i hi)
    (SpectrumInput.hroot R i) F hF
  refine ⟨Bound.cutoff E L C, ?_⟩
  intro limit hlim
  refine (hs _ (Binomial.eval_eq (Chain.vectors A x D)) limit hlim).trans ?_
  have he (n : ℕ) : Binomial.eval (Chain.vectors A x D) n =
      Integral.vectorQ ((A ^ n).mulVec x) := by
    rw [Binomial.eval_nat, Chain.pow_mulVec_eq_sum A x D hnext]
  simp only [he, SpectrumInput.shift B y M b k, Integral.vectorQ_injective.eq_iff]

/-- Original orbit indices are preserved on both sides. -/
theorem correctness
    (hh : Arithmetic.ProjectiveInput (Q472.Arithmetic.FinitePlaces.standard K))
    (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)
    (hs : L.s = {1}) (hd : 1 ≤ L.d 1)
    (hsep : Branch.Separated R.s) (i : ↥R.s) (hi : i.val ≠ 1)
    (F : ℕ) (hF : Module.finrank ℚ K ≤ F) :
    ∃ cutoff : ℕ, ∀ limit ≥ cutoff,
      (run (A ^ N) ((A ^ (N*j+a)).mulVec x) (L.d 1) hd
        (LeftBranch.chain A x L hs).1 (LeftBranch.chain A x L hs).2
        (B ^ M) ((B ^ (M*k+b)).mulVec y) (Period.degreePeriod F) limit = true ↔
        ∃ m n : ℕ, (A ^ (N*(n+j)+a)).mulVec x = (B ^ (M*(m+k)+b)).mulVec y) := by
  obtain ⟨cutoff, h⟩ := chain_correct hh (A ^ N) ((A ^ (N*j+a)).mulVec x)
    (L.d 1) hd (LeftBranch.chain A x L hs).1 (LeftBranch.chain A x L hs).2
    B y R hsep i hi F hF
  refine ⟨cutoff, fun limit hlim => ?_⟩
  simpa only [SpectrumInput.shift A x N a j] using h limit hlim

end Q472.Univariate.Branches
