import Q472.PolynomialCase.FromBranch
import Q472.Univariate.EffectiveFixed
import Q472.Univariate.EffectiveOrbit

/-!
A constant sampled branch reduces to its initial integer vector. The other
branch can have arbitrary support. Its coordinate differences with that
target determine the term count and the list used for the height estimates.
-/

namespace Q472.Univariate.EffectiveConstant

open Q472.Spectrum

variable {r : ℕ} {K : Type*} [Field K] [NumberField K] [DecidableEq K]

omit [DecidableEq K] in
theorem constant_on_branch (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ) {N a j : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (hs : L.s = ∅ ∨ (L.s = {1} ∧ L.d 1 = 0)) (n : ℕ) :
    (A ^ (N * (n + j) + a)).mulVec x = (A ^ (N * j + a)).mulVec x := by
  have hfixed : (A ^ N).mulVec ((A ^ (N * j + a)).mulVec x) =
      (A ^ (N * j + a)).mulVec x := by
    rcases hs with he | ⟨ho, hd⟩
    · rw [Q472.PolynomialCase.FromBranch.zero_start A x L he, Matrix.mulVec_zero]
    · have h := (LeftBranch.chain A x L ho).2
      rw [hd, Nat.zero_add, pow_one, Matrix.sub_mulVec, Matrix.one_mulVec] at h
      exact sub_eq_zero.mp h
  rw [← SpectrumInput.shift A x N a j n]
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfixed]

variable (w : ℕ) (height : ℕ → ℕ) (lower : List K → ℕ)

def solve (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)
    (hs : L.s = ∅ ∨ (L.s = {1} ∧ L.d 1 = 0)) (roots : List K) : Bool :=
  let target := (A ^ (N * j + a)).mulVec x
  let data := EffectiveOrbit.data B M roots R.x R.d
  let residual := EffectiveSeries.fixedResidual (Integral.vectorQ target) data
  EffectiveFixed.run (B ^ M) ((B ^ (M * k + b)).mulVec y) target data w
    (height (EffectiveCutoff.terms residual)) (lower (EffectiveCutoff.values residual w))

theorem solve_iff
    (σ : K →+* ℂ) (hw : Module.finrank ℚ K ≤ w)
    (hheight : ∀ t, EffectiveLimit.Projective K t (height t))
    (hlower : ∀ xs, EffectiveLimit.Lower xs (lower xs))
    (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)
    (hs : L.s = ∅ ∨ (L.s = {1} ∧ L.d 1 = 0)) (roots : List K)
    (hn : roots.Nodup) (he : roots.toFinset = R.s) :
    solve w height lower A B x y L R hs roots = true ↔
      ∃ m n : ℕ, (A ^ (N * (n + j) + a)).mulVec x = (B ^ (M * (m + k) + b)).mulVec y := by
  have ht := EffectiveFixed.run_iff σ (B ^ M) ((B ^ (M * k + b)).mulVec y)
    ((A ^ (N * j + a)).mulVec x) (EffectiveOrbit.data B M roots R.x R.d)
    w _ _ (EffectiveOrbit.eval_data R roots hn he) hw (hheight _) (hlower _)
  refine ht.trans ?_
  constructor
  · rintro ⟨m, hm⟩
    rw [RightOrbit.values, SpectrumInput.shift B y M b k] at hm
    exact ⟨m, 0, (constant_on_branch A x L hs 0).trans hm⟩
  · rintro ⟨m, n, hm⟩
    refine ⟨m, ?_⟩
    rw [RightOrbit.values, SpectrumInput.shift B y M b k]
    exact (constant_on_branch A x L hs n).symm.trans hm

end Q472.Univariate.EffectiveConstant
