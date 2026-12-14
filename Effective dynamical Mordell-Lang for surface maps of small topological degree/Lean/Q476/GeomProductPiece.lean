import Mathlib
import Q476.GeomBlocks
import Q476.GeomPivotBasis

/-!
# The multigraded piece is the product of powers of coordinate spans

The algebra may have zero divisors and the coordinate blocks may be empty.
Both inclusions are proved before taking dimensions.
-/

namespace Q476.GeomProductPiece

open scoped Pointwise Classical
noncomputable section

variable (K : Type*) [Field K] {R σ : Type*} [CommRing R] [Algebra K R] [Fintype σ]
  (block : σ → Fin 3) (f : σ → R)

private def axis (i : Fin 3) (m : ℕ) (j : Fin 3) := if i = j then m else 0

private def value (d : σ →₀ ℕ) : R := d.prod fun a m => f a ^ m

private def layer (n : Fin 3 → ℕ) : Submodule K R :=
  GeomPivotBasis.piece K (fun d : σ →₀ ℕ => GeomBlocks.degree block d) (value f) n

private def productSpace (n : Fin 3 → ℕ) : Submodule K R :=
  ∏ i : Fin 3, (Submodule.span K (f '' {a | block a = i})) ^ n i

private theorem degree_add (d e : σ →₀ ℕ) :
    GeomBlocks.degree block (d + e : σ →₀ ℕ) =
      GeomBlocks.degree block d + GeomBlocks.degree block e := by
  funext i
  simp only [GeomBlocks.degree, Finsupp.add_apply, Finset.sum_add_distrib, Pi.add_apply]

omit [Fintype σ] in
private theorem value_add (d e : σ →₀ ℕ) : value f (d + e) = value f d * value f e :=
  Finsupp.prod_add_index' (h := fun a m => f a ^ m)
    (fun a => pow_zero (f a)) (fun a m n => pow_add (f a) m n)

private theorem degree_single (a : σ) (m : ℕ) :
    GeomBlocks.degree block (Finsupp.single a m) = axis (block a) m := by
  funext i
  by_cases ha : block a = i
  · subst i
    unfold GeomBlocks.degree
    rw [Finset.sum_eq_single (⟨a, rfl⟩ : {j : σ // block j = block a})]
    · simp [axis]
    · intro j _ hj
      have hne : j.val ≠ a := fun h => hj (Subtype.ext h)
      simp [hne]
    · simp
  · rw [axis, ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro j _
    have hne : j.val ≠ a := fun h => ha (h ▸ j.property)
    simp [hne]

omit [Fintype σ] in
private theorem value_single (a : σ) (m : ℕ) :
    value f (Finsupp.single a m) = f a ^ m :=
  Finsupp.prod_single_index (h := fun j n => f j ^ n) (pow_zero (f a))

private theorem layer_mul (n r : Fin 3 → ℕ) :
    layer K block f n * layer K block f r ≤ layer K block f (n + r) := by
  unfold layer GeomPivotBasis.piece
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨d, hd, rfl⟩, _, ⟨e, he, rfl⟩, rfl⟩
  change GeomBlocks.degree block d = n at hd
  change GeomBlocks.degree block e = r at he
  refine ⟨d + e, ?_, value_add f d e⟩
  exact (degree_add block d e).trans (congrArg₂ (· + ·) hd he)

private theorem layer_unit : 1 ≤ layer K block f 0 := by
  apply Submodule.one_le.mpr
  apply Submodule.subset_span
  refine ⟨0, ?_, ?_⟩
  · change GeomBlocks.degree block (0 : σ →₀ ℕ) = 0
    funext i
    simp [GeomBlocks.degree]
  · simp [value]

private theorem block_pow_le (i : Fin 3) (m : ℕ) :
    (Submodule.span K (f '' {a | block a = i})) ^ m ≤ layer K block f (axis i m) := by
  have first : Submodule.span K (f '' {a | block a = i}) ≤ layer K block f (axis i 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change block a = i at ha
    apply Submodule.subset_span
    refine ⟨Finsupp.single a 1, ?_, ?_⟩
    · exact (degree_single block a 1).trans (congrArg (fun j => axis j 1) ha)
    · simp [value_single]
  induction m with
  | zero =>
    have hzero : axis i 0 = 0 := by funext j; simp [axis]
    rw [pow_zero, hzero]
    exact layer_unit K block f
  | succ m ih =>
    have hsucc : axis i (m + 1) = axis i m + axis i 1 := by
      funext j
      by_cases h : i = j <;> simp [axis, h]
    rw [pow_succ, hsucc]
    refine le_trans ?_ (layer_mul K block f (axis i m) (axis i 1))
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (ih hx) (first hy)

private theorem product_le_layer (n : Fin 3 → ℕ) :
    productSpace K block f n ≤ layer K block f n := by
  have aux (s : Finset (Fin 3)) :
      (∏ i ∈ s, (Submodule.span K (f '' {a | block a = i})) ^ n i) ≤
        layer K block f (∑ i ∈ s, axis i (n i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using layer_unit K block f
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine le_trans ?_ (layer_mul K block f _ _)
      exact Submodule.mul_le.mpr fun _ hx _ hy =>
        Submodule.mul_mem_mul (block_pow_le K block f i (n i) hx) (ih hy)
  have total : (∑ i, axis i (n i)) = n := by
    funext j
    simp [Finset.sum_apply, axis]
  have h := aux Finset.univ
  rw [total] at h
  exact h

omit [Fintype σ] in
private theorem product_add (n r : Fin 3 → ℕ) :
    productSpace K block f (n + r) = productSpace K block f n * productSpace K block f r := by
  simp only [productSpace, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem single_mem (a : σ) (m : ℕ) :
    value f (Finsupp.single a m) ∈
      productSpace K block f (GeomBlocks.degree block (Finsupp.single a m)) := by
  rw [degree_single, value_single]
  unfold productSpace
  rw [Finset.prod_eq_single (block a)]
  · simp only [axis, ite_true]
    have ha : f a ∈ Submodule.span K (f '' {j | block j = block a}) :=
      Submodule.subset_span ⟨a, rfl, rfl⟩
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact Submodule.one_le.mp le_rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_mem_mul ih ha
  · intro i _ hi
    simp [axis, Ne.symm hi]
  · simp

private theorem monomial_mem (d : σ →₀ ℕ) :
    value f d ∈ productSpace K block f (GeomBlocks.degree block d) := by
  have aux (s : Finset σ) :
      value f (∑ a ∈ s, Finsupp.single a (d a)) ∈
        productSpace K block f
          (GeomBlocks.degree block (∑ a ∈ s, Finsupp.single a (d a) : σ →₀ ℕ)) := by
    induction s using Finset.induction_on with
    | empty =>
      have hzero : GeomBlocks.degree block (0 : σ →₀ ℕ) = 0 := by
        funext i
        simp [GeomBlocks.degree]
      rw [Finset.sum_empty, hzero]
      have unit : (1 : R) ∈ (1 : Submodule K R) := Submodule.one_le.mp le_rfl
      simpa [value, productSpace] using unit
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, value_add, degree_add, product_add]
      exact Submodule.mul_mem_mul (single_mem K block f a (d a)) ih
  simpa only [Finsupp.univ_sum_single] using aux Finset.univ

theorem piece_eq_prod (n : Fin 3 → ℕ) :
    GeomPivotBasis.piece K (fun d : σ →₀ ℕ => GeomBlocks.degree block d)
      (fun d => d.prod fun i m => f i ^ m) n =
      ∏ i : Fin 3, (Submodule.span K (f '' {j | block j = i})) ^ n i := by
  refine le_antisymm ?_ (product_le_layer K block f n)
  apply Submodule.span_le.mpr
  rintro _ ⟨d, hd, rfl⟩
  change GeomBlocks.degree block d = n at hd
  subst n
  exact monomial_mem K block f d

end
end Q476.GeomProductPiece
