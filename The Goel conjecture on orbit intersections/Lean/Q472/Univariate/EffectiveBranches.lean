import Q472.Univariate.EffectiveMixed
import Q472.Univariate.EffectiveOrbit
import Q472.Univariate.EffectiveBinomial
import Q472.Univariate.Branches

/-! The actual residual determines the cutoff on each pair of sampled orbits. -/
namespace Q472.Univariate.EffectiveBranches
open Q472.Spectrum

variable {r : ℕ} {K : Type*} [Field K] [NumberField K] [DecidableEq K]

def residual (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (D : ℕ) (hd : 1 ≤ D)
    (hlast : ((A - 1) ^ D).mulVec x ≠ 0) (hnext : ((A - 1) ^ (D+1)).mulVec x = 0)
    (data : Fin r → List (Kˣ × List K)) :=
  EffectiveSeries.residual
    (ReaderSearch.search (Chain.vectors A x D) ⟨1, Nat.lt_succ_of_le hd⟩
      (Chain.linearIndependent_vectors A x D hlast hnext))
    (EffectiveBinomial.coeffs (Chain.vectors A x D)) data

def cutoff (w : ℕ) (height : ℕ → ℕ) (lower : List K → ℕ)
    (data : Fin r → List (Kˣ × List K)) : ℕ :=
  EffectiveCutoff.limit data w (height (EffectiveCutoff.terms data))
    (lower (EffectiveCutoff.values data w))

variable (w : ℕ) (height : ℕ → ℕ) (lower : List K → ℕ)

theorem chain_iff
    (σ : K →+* ℂ) (hw : Module.finrank ℚ K ≤ w)
    (hheight : ∀ t, EffectiveLimit.Projective K t (height t))
    (hlower : ∀ xs, EffectiveLimit.Lower xs (lower xs))
    (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (D : ℕ) (hd : 1 ≤ D)
    (hlast : ((A - 1) ^ D).mulVec x ≠ 0) (hnext : ((A - 1) ^ (D+1)).mulVec x = 0)
    (B : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (hinj : Function.Injective (RightOrbit.values B y))
    (data : Fin r → List (Kˣ × List K))
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values B y m) j : K)) :
    Branches.run A x D hd hlast hnext B y (Period.degreePeriod w)
      (cutoff w height lower (residual A x D hd hlast hnext data)) = true ↔
      ∃ m n : ℕ, (A ^ n).mulVec x = (B ^ m).mulVec y := by
  have hlin := Chain.linearIndependent_vectors A x D hlast hnext
  have ht := EffectiveMixed.run_iff B y
    (Binomial.eval (Chain.vectors A x D))
    (ReaderSearch.search (Chain.vectors A x D) ⟨1, Nat.lt_succ_of_le hd⟩ hlin)
    (Binomial.poly (Chain.vectors A x D)) (Binomial.eval_eq _)
    (Binomial.read_eval _ hd hlin) hinj data hdata
    (EffectiveBinomial.coeffs (Chain.vectors A x D))
    (EffectiveBinomial.eval_coeffs _) w _ _ σ hw (hheight _) (hlower _)
  refine ht.trans ?_
  have he (n : ℕ) : Binomial.eval (Chain.vectors A x D) n =
      Integral.vectorQ ((A ^ n).mulVec x) := by
    rw [Binomial.eval_nat, Chain.pow_mulVec_eq_sum A x D hnext]
  simp only [he, Integral.vectorQ_injective.eq_iff]

def solve (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)
    (hs : L.s = {1}) (hd : 1 ≤ L.d 1) (roots : List K) : Bool :=
  let v := (A ^ (N*j+a)).mulVec x
  let z := residual (A ^ N) v (L.d 1) hd
    (LeftBranch.chain A x L hs).1 (LeftBranch.chain A x L hs).2
    (EffectiveOrbit.data B M roots R.x R.d)
  Branches.run (A ^ N) v (L.d 1) hd
    (LeftBranch.chain A x L hs).1 (LeftBranch.chain A x L hs).2
    (B ^ M) ((B ^ (M*k+b)).mulVec y) (Period.degreePeriod w) (cutoff w height lower z)

theorem solve_iff
    (σ : K →+* ℂ) (hw : Module.finrank ℚ K ≤ w)
    (hheight : ∀ t, EffectiveLimit.Projective K t (height t))
    (hlower : ∀ xs, EffectiveLimit.Lower xs (lower xs))
    (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)
    (hs : L.s = {1}) (hd : 1 ≤ L.d 1) (roots : List K)
    (hn : roots.Nodup) (he : roots.toFinset = R.s)
    (hsep : Branch.Separated R.s) (i : ↥R.s) (hi : i.val ≠ 1) :
    solve w height lower A B x y L R hs hd roots = true ↔
      ∃ m n : ℕ, (A ^ (N*(n+j)+a)).mulVec x = (B ^ (M*(m+k)+b)).mulVec y := by
  have hinj : Function.Injective (RightOrbit.values (B ^ M) ((B ^ (M*k+b)).mulVec y)) := by
    intro u v huv
    have h := congrArg (SpectrumInput.project R i) huv
    rw [SpectrumInput.hroot, SpectrumInput.hroot] at h
    exact (injective_pow_iff_not_isOfFinOrder.mpr (R.base_infinite hsep i hi)) (Units.ext h)
  have ht := chain_iff w height lower σ hw hheight hlower
    (A ^ N) ((A ^ (N*j+a)).mulVec x) (L.d 1) hd
    (LeftBranch.chain A x L hs).1 (LeftBranch.chain A x L hs).2
    (B ^ M) ((B ^ (M*k+b)).mulVec y) hinj
    (EffectiveOrbit.data B M roots R.x R.d) (EffectiveOrbit.eval_data R roots hn he)
  refine ht.trans ?_
  simp only [SpectrumInput.shift A x N a j, SpectrumInput.shift B y M b k]

end Q472.Univariate.EffectiveBranches
