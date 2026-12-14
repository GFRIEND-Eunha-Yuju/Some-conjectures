import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! The Galois orbit before and after taking a common positive power (§7). -/

namespace Q474.Counter

open Polynomial

variable {K ι : Type*} [Field K]

/-- Nondegeneracy persists for every common positive exponent, in particular
for the exponent used to remove torsion in the generated group. -/
theorem rootFamily_pow_injective (b : ι → Kˣ)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j)) {w : ℕ} (hw : 0 < w) :
    Function.Injective (fun i => b i ^ w) := by
  intro i j he
  change b i ^ w = b j ^ w at he
  by_contra hne
  apply hnt i j hne
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨w, hw, by rw [div_pow, he, div_self']⟩

/-- The indices in the exponent group are distinct even before a choice of basis. -/
theorem rootFamily_index_injective {Γ : Type*} [CommGroup Γ] (b : ι → Kˣ)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j)) {w : ℕ} (hw : 0 < w)
    (χ : Γ →* Kˣ) (g : ι → Γ) (hg : ∀ i, χ (g i) = b i ^ w) :
    Function.Injective g := by
  intro i j hij
  apply rootFamily_pow_injective b hnt hw
  exact (hg i).symm.trans ((congrArg χ hij).trans (hg j))

variable [Algebra ℚ K] {f : ℚ[X]}

/-- The leading coefficient cancels when comparing the two minimal polynomials. -/
theorem aeval_root_transitive [Normal ℚ K] (hf : Irreducible f)
    {x y : K} (hx : aeval x f = 0) (hy : aeval y f = 0) :
    ∃ σ : K ≃ₐ[ℚ] K, σ x = y := by
  have he : minpoly ℚ y = minpoly ℚ x :=
    (minpoly.eq_of_irreducible hf hy).symm.trans (minpoly.eq_of_irreducible hf hx)
  apply minpoly.exists_algEquiv_of_root (show IsAlgebraic ℚ y from ⟨f, hf.ne_zero, hy⟩)
  rw [he, minpoly.aeval]

/-- The actual root set in a splitting field is transitive. -/
theorem splitting_rootSet_transitive [IsSplittingField ℚ K f] (hf : Irreducible f)
    {x y : K} (hx : x ∈ f.rootSet K) (hy : y ∈ f.rootSet K) :
    ∃ σ : K ≃ₐ[ℚ] K, σ x = y := by
  let : Normal ℚ K := Normal.of_isSplittingField f
  exact aeval_root_transitive hf (aeval_eq_zero_of_mem_rootSet hx)
    (aeval_eq_zero_of_mem_rootSet hy)

theorem rootFamily_transitive [Normal ℚ K] (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K)) (i j : ι) :
    ∃ σ : K ≃ₐ[ℚ] K, σ (b i : K) = (b j : K) := by
  apply aeval_root_transitive hf
  · simpa only [IsRoot.def, eval_map_algebraMap] using hb i
  · simpa only [IsRoot.def, eval_map_algebraMap] using hb j

theorem rootFamily_stable (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (σ : K ≃ₐ[ℚ] K) (i : ι) :
    ∃ j, σ (b i : K) = (b j : K) := by
  have hi : (b i : K) ∈ f.rootSet K := by
    refine mem_rootSet.mpr ⟨hf.ne_zero, ?_⟩
    simpa only [IsRoot.def, eval_map_algebraMap] using hb i
  have hs : σ (b i : K) ∈ f.rootSet K := rootSet_mapsTo σ.toAlgHom hi
  obtain ⟨j, hj⟩ := hall (σ (b i : K)) (by
    rw [IsRoot.def, eval_map_algebraMap]
    exact aeval_eq_zero_of_mem_rootSet hs)
  exact ⟨j, hj.symm⟩

theorem rootFamily_pow_transitive [Normal ℚ K] (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K)) (w : ℕ) (i j : ι) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ((b i : K) ^ w) = (b j : K) ^ w := by
  obtain ⟨σ, hσ⟩ := rootFamily_transitive hf b hb i j
  exact ⟨σ, by rw [map_pow, hσ]⟩

theorem rootFamily_pow_stable (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (w : ℕ) (σ : K ≃ₐ[ℚ] K) (i : ι) :
    ∃ j, σ ((b i : K) ^ w) = (b j : K) ^ w := by
  obtain ⟨j, hj⟩ := rootFamily_stable hf b hb hall σ i
  exact ⟨j, by rw [map_pow, hj]⟩

end Q474.Counter
