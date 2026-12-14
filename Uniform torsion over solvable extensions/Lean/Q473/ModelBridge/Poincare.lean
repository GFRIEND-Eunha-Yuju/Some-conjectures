import Q473.ModelBridge.RationalDecomposition
import Q473.ModelBridge.FactorEntries

/-! Formation of the rational matrix representation from a pair of
isogenies. On the product the only endomorphism data are the individual
maps from one simple factor to another. -/

noncomputable section
open Q473.Variety
namespace Q473.ModelBridge

private def isogenyEquiv {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] (f : U →ₗ[ℚ] W) (j : W →ₗ[ℚ] U)
    (n : ℕ) (hn : 0 < n)
    (hj : ∀ x, j (f x) = (n : ℚ) • x)
    (hf : ∀ x, f (j x) = (n : ℚ) • x) : U ≃ₗ[ℚ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := f.map_smul
  invFun x := (n : ℚ)⁻¹ • j x
  left_inv x := by
    change (n : ℚ)⁻¹ • j (f x) = x
    rw [hj, inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)]
  right_inv x := by
    rw [map_smul, hf, inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)]

variable {K : Type} [Field K] {A : AbelianVariety K}
  {N σ : Type} [Fintype N] [DecidableEq N]

/-- The two maps on rational homology come from the two isogenies.
Off-diagonal entries between distinct simple types vanish. Within one
type each entry is the action of an integral endomorphism. -/
def PoincareData (A : AbelianVariety K) (M : σ → Matrix N N ℤ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
    (X : B → SimpleData A) (m : B → ℕ)
    (f : (N → ℚ) →ₗ[ℚ] (∀ b, Fin (m b) → (X b).V))
    (j : (∀ b, Fin (m b) → (X b).V) →ₗ[ℚ] (N → ℚ))
    (n : ℕ), 0 < n ∧
    (∀ x, j (f x) = (n : ℚ) • x) ∧ (∀ x, f (j x) = (n : ℚ) • x) ∧
    (∀ b, (X b).AlgebraSplits) ∧
    ∀ a : σ, let T := f.comp ((Matrix.toLin' ((M a).map (fun z => (z : ℚ)))).comp j)
    (∀ (b c : B), b ≠ c → ∀ (i : Fin (m b)) (k : Fin (m c)) (v : (X c).V),
      T (Pi.single c (Pi.single k v)) b i = 0) ∧
    ∀ (b : B) (i k : Fin (m b)), ∃ u : (X b).O, ∀ v : (X b).V,
      T (Pi.single b (Pi.single k v)) b i = (X b).ι u • v

theorem PoincareData.rational {M : σ → Matrix N N ℤ} (h : PoincareData A M) :
    RationalDecomposition A M := by
  obtain ⟨B, finB, decB, X, m, f, j, n, hn, hj, hf, hs, hT⟩ := h
  letI : Fintype B := finB
  letI : DecidableEq B := decB
  choose u hu using fun a => (hT a).2
  let P : σ → ∀ b, Matrix (Fin (m b)) (Fin (m b)) (X b).D :=
    fun a b => Matrix.of fun i k => (X b).ι (u a b i k)
  refine ⟨B, finB, X, m, isogenyEquiv f j n hn hj hf,
    fun a b => Matrix.of fun i k => algebraMap ℚ (X b).D (n : ℚ)⁻¹ * P a b i k,
    hs, ?_⟩
  intro a v b i
  let L := Matrix.toLin' ((M a).map (fun z => (z : ℚ)))
  let T := f.comp (L.comp j)
  have heq : f (L v) = (n : ℚ)⁻¹ • T (f v) := by
    change f (L v) = (n : ℚ)⁻¹ • f (L (j (f v)))
    rw [hj, map_smul, map_smul, inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)]
  have entries := factor_entries (V := fun b => (X b).V) (D := fun b => (X b).D)
    m T (P a) (hT a).1 (hu a) (f v) b i
  change f (L v) b i = ∑ k, (algebraMap ℚ (X b).D (n : ℚ)⁻¹ * P a b i k) • f v b k
  rw [heq, Pi.smul_apply, Pi.smul_apply, entries, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul, IsScalarTower.algebraMap_smul]

theorem PoincareData.split {M : σ → Matrix N N ℤ} (h : PoincareData A M) :
    SplitHomology A M :=
  h.rational.split

end Q473.ModelBridge
