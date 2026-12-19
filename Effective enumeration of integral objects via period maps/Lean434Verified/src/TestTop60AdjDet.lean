import TestTop60Equations
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! Change of coordinates for algebraic adjunction, before any sheaf theory.
The order of the normal labels is fixed. No basis of a residue field is used. -/
noncomputable section
namespace Q478.Top60.Adj
open Function Module OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {I : Type} [Fintype I] [DecidableEq I] {n d : ℕ}

omit [DecidableEq I] in
/-- The lower right block of the change of basis is intrinsic on the quotient. -/
lemma right_coord (f : A →+* B) (p : M →ₛₗ[f] N)
    (b : Basis (I ⊕ Fin n) A M) (c : Basis (Fin n) B N)
    (hl : ∀ j, p (b (.inl j)) = 0) (hr : ∀ k, p (b (.inr k)) = c k)
    (x : M) (k : Fin n) : f (b.repr x (.inr k)) = c.repr (p x) k := by
  have h : p x = ∑ j, f (b.repr x (.inr j)) • c j := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, Fintype.sum_sum_type]
    simp only [map_smulₛₗ, hl, hr, smul_zero, Finset.sum_const_zero, zero_add]
  rw [h]
  simp [Basis.repr_self, Finsupp.single_apply]

/-- Change each normal by a multiple plus an error in the defining ideal.
The tangent columns are completely arbitrary, not necessarily a chart. -/
theorem block_det (f : A →+* B) (p : M →ₛₗ[f] N)
    (b : Basis (I ⊕ Fin n) A M) (c : Basis (Fin n) B N)
    (hl : ∀ j, p (b (.inl j)) = 0) (hr : ∀ k, p (b (.inr k)) = c k)
    (t u : I → A) (ht : ∀ j, f (t j) = 0) (v m : I → M)
    (hv : ∀ j, v j = u j • b (.inl j) + t j • m j) (y : Fin n → M) :
    f (b.det (Sum.elim v y)) = f (∏ j, u j) * c.det (p ∘ y) := by
  let T : Matrix I (Fin n) B := Matrix.of fun i j ↦ f (b.repr (y j) (.inl i))
  have he : f.mapMatrix (b.toMatrix (Sum.elim v y)) =
      Matrix.fromBlocks (Matrix.diagonal (f ∘ u)) T 0 (c.toMatrix (p ∘ y)) := by
    ext (i|i) (j|j)
    · change f (b.repr (v j) (.inl i)) = Matrix.diagonal (f ∘ u) i j
      by_cases h : i = j
      · subst i; simp [hv, ht]
      · simp [hv, ht, Basis.repr_self, h]
    · rfl
    · change f (b.repr (v j) (.inr i)) = 0
      simp [hv, ht, Basis.repr_self]
    · exact right_coord f p b c hl hr (y j) i
  rw [Basis.det_apply, f.map_det, he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    map_prod, Basis.det_apply]
  rfl

/-- Evaluate a top alternating map on an arbitrary tuple in the chart. -/
theorem alt_det (b : Basis (Fin d) A M) {P : Type} [AddCommGroup P] [Module A P]
    (F : M [⋀^Fin d]→ₗ[A] P) (v : Fin d → M) : F v = b.det v • F b := by
  let l := LinearMap.toSpanSingleton A P (F b)
  have h : F = l.compAlternatingMap b.det := by
    refine b.ext_alternating fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change F (b ∘ σ) = (l.compAlternatingMap b.det) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [l, Basis.det_self]
  exact DFunLike.congr_fun h v

theorem oriented_det (e : (I ⊕ Fin n) ≃ Fin d) (b : Basis (I ⊕ Fin n) A M)
    {P : Type} [AddCommGroup P] [Module A P] (F : M [⋀^Fin d]→ₗ[A] P)
    (v : I ⊕ Fin n → M) : F (v ∘ e.symm) = b.det v • F (b ∘ e.symm) := by
  rw [alt_det (b.reindex e) F, Basis.det_reindex]
  simp [Function.comp_def]

end Q478.Top60.Adj
