import Q474.Counter.RootOrbit
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Index the characteristic roots by the root set itself, with no chosen ordering. -/

namespace Q474.Counter

open Polynomial

variable {K : Type*} [Field K] [Algebra ℚ K] {f : ℚ[X]}

theorem splitting_rootSet_card [IsSplittingField ℚ K f] (hf : Irreducible f) :
    Fintype.card (f.rootSet K) = f.natDegree :=
  card_rootSet_eq_natDegree hf.separable (IsSplittingField.splits K f)

theorem rootSet_ne_zero (hf : Irreducible f) (hd : 1 < f.natDegree)
    {x : K} (hx : x ∈ f.rootSet K) : x ≠ 0 := by
  intro he
  apply hf.not_isRoot_of_natDegree_ne_one hd.ne' (x := (0 : ℚ))
  apply (isRoot_map_iff (algebraMap ℚ K).injective).mp
  rw [map_zero, ← he, IsRoot.def, eval_map_algebraMap]
  exact aeval_eq_zero_of_mem_rootSet hx

/-- The complete family of characteristic roots as units. -/
noncomputable def splittingRootUnit (hf : Irreducible f) (hd : 1 < f.natDegree)
    (x : f.rootSet K) : Kˣ :=
  Units.mk0 x.val (rootSet_ne_zero hf hd x.property)

@[simp] theorem splittingRootUnit_val (hf : Irreducible f) (hd : 1 < f.natDegree)
    (x : f.rootSet K) : (splittingRootUnit hf hd x : K) = x.val := rfl

theorem splittingRootUnit_injective (hf : Irreducible f) (hd : 1 < f.natDegree) :
    Function.Injective (splittingRootUnit (K := K) hf hd) := by
  intro x y h
  exact Subtype.ext (congrArg (fun u : Kˣ => (u : K)) h)

theorem splittingRootUnit_isRoot (hf : Irreducible f) (hd : 1 < f.natDegree)
    (x : f.rootSet K) :
    (f.map (algebraMap ℚ K)).IsRoot (splittingRootUnit hf hd x : K) := by
  rw [splittingRootUnit_val, IsRoot.def, eval_map_algebraMap]
  exact aeval_eq_zero_of_mem_rootSet x.property

theorem splittingRootUnit_complete (hf : Irreducible f) (hd : 1 < f.natDegree)
    (x : K) (hx : (f.map (algebraMap ℚ K)).IsRoot x) :
    ∃ i : f.rootSet K, (splittingRootUnit hf hd i : K) = x := by
  rw [IsRoot.def, eval_map_algebraMap] at hx
  exact ⟨⟨x, mem_rootSet.mpr ⟨hf.ne_zero, hx⟩⟩, rfl⟩

/-- A complete nondegenerate family indexed by any finite type has the
correct size. This lets the support calculation use its given indexing. -/
theorem rootFamily_card {ι : Type*} [Fintype ι] [IsSplittingField ℚ K f]
    (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j)) :
    Fintype.card ι = f.natDegree := by
  let index : ι → f.rootSet K := fun i => ⟨(b i : K), mem_rootSet.mpr
    ⟨hf.ne_zero, by simpa only [IsRoot.def, eval_map_algebraMap] using hb i⟩⟩
  have hi : Function.Injective index := by
    intro i j hij
    have hu : b i = b j := Units.ext (congrArg (fun x : f.rootSet K => x.val) hij)
    exact rootFamily_pow_injective b hnt (w := 1) Nat.one_pos
      (congrArg (fun u : Kˣ => u ^ (1 : ℕ)) hu)
  have hs : Function.Surjective index := by
    intro x
    obtain ⟨i, hi'⟩ := hall x.val (by
      rw [IsRoot.def, eval_map_algebraMap]
      exact aeval_eq_zero_of_mem_rootSet x.property)
    exact ⟨i, Subtype.ext hi'⟩
  exact (Fintype.card_congr (Equiv.ofBijective index ⟨hi, hs⟩)).trans
    (splitting_rootSet_card (K := K) hf)

end Q474.Counter
