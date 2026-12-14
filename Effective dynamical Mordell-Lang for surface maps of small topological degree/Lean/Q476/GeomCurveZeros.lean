import Mathlib

/-!
# Q476. Counting zeros by the linear Hilbert function

For a degree-r form on an integral curve, multiplication embeds the
degree-n space into the kernel of restriction in degree n+r. Interpolation
at any finite collection of zeros makes restriction surjective for large n.
-/

namespace Q476.GeomCurveZeros

variable {K Z : Type*} [Field K]

def restriction (U : Submodule K (Z → K)) (s : Finset Z) : U →ₗ[K] (↥s → K) where
  toFun f i := f.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (V : ℕ → Submodule K (Z → K))
    (product : ∀ {n m : ℕ} {f g : Z → K}, f ∈ V n → g ∈ V m → f * g ∈ V (n + m))
    (separate : ∀ z w : Z, ∃ f ∈ V 1, f z ≠ 0 ∧ (w ≠ z → f w = 0))

include product separate in
/-- Each factor kills one point distinct from z. Extra factors pad the degree. -/
theorem interpolate_one (z : Z) (s : Finset Z) (m : ℕ) :
    ∃ f ∈ V (m + 1 + s.card), f z ≠ 0 ∧ ∀ w ∈ s, w ≠ z → f w = 0 := by
  classical
  have pad : ∃ f ∈ V (m + 1), f z ≠ 0 := by
    obtain ⟨g, hg, hz, _⟩ := separate z z
    clear s
    induction m with
    | zero => exact ⟨g, hg, hz⟩
    | succ m ih =>
      obtain ⟨f, hf, hn⟩ := ih
      exact ⟨f * g, product hf hg, mul_ne_zero hn hz⟩
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f, hf, hn⟩ := pad
    exact ⟨f, hf, hn, by simp⟩
  | @insert w s hws ih =>
    obtain ⟨f, hf, hn, vanish⟩ := ih
    obtain ⟨g, hg, hz, hw⟩ := separate z w
    rw [Finset.card_insert_of_notMem hws, ← Nat.add_assoc]
    refine ⟨f * g, product hf hg, mul_ne_zero hn hz, ?_⟩
    intro u hu hne
    rw [Pi.mul_apply]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [hw hne, mul_zero]
    · rw [vanish u hu hne, zero_mul]

include product separate in
theorem restriction_surjective (s : Finset Z) (m : ℕ) :
    Function.Surjective (restriction (V (m + 1 + s.card)) s) := by
  classical
  choose f hf hn vanish using fun i : ↥s => interpolate_one V product separate i.val s m
  intro y
  refine ⟨⟨∑ i : ↥s, (y i / f i i.val) • f i, ?_⟩, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
  · funext j
    change (∑ i : ↥s, (y i / f i i.val) • f i) j.val = y j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact div_mul_cancel₀ (y j) (hn j)
    · intro i _ hij
      have hji : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
      rw [Pi.smul_apply, vanish i j.val j.property hji, smul_zero]
    · simp

/-- Closed zero sets and irreducibility give cancellation, without a choice
of normalization for the projective coordinates. -/
theorem cancel_of_irreducible [TopologicalSpace Z]
    (irreducible : IsPreirreducible (Set.univ : Set Z))
    (closed : ∀ n, ∀ f ∈ V n, IsClosed {z | f z = 0})
    {r : ℕ} {F : Z → K} (hF : F ∈ V r) (nonzero : ∃ z, F z ≠ 0)
    (n : ℕ) (f g : V n) (eq : f.val * F = g.val * F) : f = g := by
  have cover : Set.univ ⊆ {z | (f.val - g.val) z = 0} ∪ {z | F z = 0} := by
    intro z _
    have hz : (f.val - g.val) z * F z = 0 := by
      rw [Pi.sub_apply, sub_mul]
      exact sub_eq_zero.mpr (congrFun eq z)
    exact mul_eq_zero.mp hz
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp irreducible _ _
    (closed n _ ((V n).sub_mem f.property g.property)) (closed r _ hF) cover with h | h
  · apply Subtype.ext
    exact sub_eq_zero.mp (funext fun z => h (Set.mem_univ z))
  · obtain ⟨z, hz⟩ := nonzero
    exact (hz (h (Set.mem_univ z))).elim

variable [∀ n, Module.Finite K (V n)]

include product separate in
theorem card_zeros_le {r D : ℕ} {F : Z → K} (hF : F ∈ V r)
    (cancel : ∀ n, ∀ f g : V n, f.val * F = g.val * F → f = g)
    (c : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (V n) : ℝ) = (D : ℝ) * n + c)
    (s : Finset Z) (zeros : (↑s : Set Z) ⊆ {z | F z = 0}) :
    s.card ≤ r * D := by
  classical
  obtain ⟨N, hN⟩ := hilbert
  let n := N + 1 + s.card
  let ev := restriction (V (n + r)) s
  have onto : Function.Surjective ev := by
    unfold ev
    rw [show n + r = N + r + 1 + s.card by unfold n; omega]
    exact restriction_surjective V product separate s (N + r)
  have killed (f : V n) :
      (⟨f.val * F, product f.property hF⟩ : V (n + r)) ∈ LinearMap.ker ev := by
    apply LinearMap.mem_ker.mpr
    funext i
    change f.val i.val * F i.val = 0
    exact mul_eq_zero_of_right _ (zeros i.property)
  let into : V n →ₗ[K] LinearMap.ker ev :=
    { toFun := fun f => ⟨⟨f.val * F, product f.property hF⟩, killed f⟩
      map_add' := by
        intro f g
        exact Subtype.ext (Subtype.ext (add_mul f.val g.val F))
      map_smul' := by
        intro a f
        exact Subtype.ext (Subtype.ext (smul_mul_assoc a f.val F)) }
  have injective : Function.Injective into := by
    intro f g h
    exact cancel n f g (congrArg (fun u : LinearMap.ker ev => u.val.val) h)
  have kernelBound := LinearMap.finrank_le_finrank_of_injective injective
  have rank := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi,
    Fintype.card_coe] at rank
  have bound : s.card + Module.finrank K (V n) ≤ Module.finrank K (V (n + r)) :=
    (Nat.add_le_add_left kernelBound s.card).trans_eq rank
  have realBound : (s.card : ℝ) + Module.finrank K (V n) ≤
      Module.finrank K (V (n + r)) := by exact_mod_cast bound
  rw [hN n (by unfold n; omega), hN (n + r) (by unfold n; omega),
    show ((n + r : ℕ) : ℝ) = (n : ℝ) + r by exact Nat.cast_add n r] at realBound
  have result : (s.card : ℝ) ≤ (r : ℝ) * D := by linarith only [realBound]
  exact_mod_cast result

include product separate in
theorem finite_zero_set [TopologicalSpace Z]
    (irreducible : IsPreirreducible (Set.univ : Set Z))
    (closed : ∀ n, ∀ f ∈ V n, IsClosed {z | f z = 0})
    {r D : ℕ} {F : Z → K} (hF : F ∈ V r) (nonzero : ∃ z, F z ≠ 0)
    (c : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (V n) : ℝ) = (D : ℝ) * n + c) :
    {z | F z = 0}.Finite := by
  by_contra infinite
  obtain ⟨s, hs, card⟩ := Set.Infinite.exists_subset_card_eq infinite (r * D + 1)
  have bound := card_zeros_le V product separate hF
    (cancel_of_irreducible V irreducible closed hF nonzero) c hilbert s hs
  omega

end Q476.GeomCurveZeros
