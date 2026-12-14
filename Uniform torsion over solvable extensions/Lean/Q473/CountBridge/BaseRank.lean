import Q473.CountBridge.GeomFibers

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

namespace Q473.CountBridge

universe u

theorem dim_eq_affine_ring (A : Scheme.{u}) [IsAffine A] :
    topologicalKrullDim A = ringKrullDim Γ(A, ⊤) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq _ A.isoSpec.hom.homeomorph.isHomeomorph

/-- The coordinate algebra of the finite cover is module finite, so
contraction takes every strict prime chain to a strict prime chain. -/
theorem dim_le_of_finite_affine {A B : Scheme.{u}} [IsAffine A]
    (π : B ⟶ A) [AlgebraicGeometry.IsFinite π] :
    topologicalKrullDim B ≤ topologicalKrullDim A := by
  let : IsAffine B := isAffine_of_isAffineHom π
  have hf : π.appTop.hom.Finite := π.finite_app ⊤ (isAffineOpen_top A)
  let : Algebra Γ(A, ⊤) Γ(B, ⊤) := π.appTop.hom.toAlgebra
  let : Module.Finite Γ(A, ⊤) Γ(B, ⊤) := hf
  rw [dim_eq_affine_ring B, dim_eq_affine_ring A]
  exact dim_le_of_quasiFinite

theorem dim_le_of_preimmersion_range {A S : Scheme.{u}}
    (a : A ⟶ S) [IsPreimmersion a] {V : Set S} (ha : Set.range a ⊆ V) :
    topologicalKrullDim A ≤ topologicalKrullDim V := by
  let f : A → V := fun z => ⟨a z, ha ⟨z, rfl⟩⟩
  have hf : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact a.isEmbedding.isInducing
  exact hf.topologicalKrullDim_le

theorem exists_dim_eq_of_lt {X : Type u} [TopologicalSpace X] [IrreducibleSpace X]
    {d : ℕ} (hd : topologicalKrullDim X < d) :
    ∃ m : ℕ, m < d ∧ topologicalKrullDim X = m := by
  have hn : topologicalKrullDim X ≠ ⊥ :=
    Order.krullDim_ne_bot_iff.mpr
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩⟩
  let : FiniteDimensionalOrder (IrreducibleCloseds X) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨hn, hd.ne_top⟩
  have he := Order.krullDim_eq_length_of_finiteDimensionalOrder (α := IrreducibleCloseds X)
  exact ⟨_, Nat.cast_lt.mp (he.symm.trans_lt hd), he⟩

theorem piece_base_rank {A B S : Scheme.{u}} [IsAffine A] [IrreducibleSpace B]
    (π : B ⟶ A) [AlgebraicGeometry.IsFinite π] (a : A ⟶ S) [IsPreimmersion a]
    {V : Set S} (ha : Set.range a ⊆ V) {d : ℕ} (hd : topologicalKrullDim V < d) :
    ∃ m : ℕ, m < d ∧ topologicalKrullDim B = m :=
  exists_dim_eq_of_lt
    (((dim_le_of_finite_affine π).trans (dim_le_of_preimmersion_range a ha)).trans_lt hd)

end Q473.CountBridge
