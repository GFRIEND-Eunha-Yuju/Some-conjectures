import Mathlib

/-! # Finite affine charts of a finite type scheme over a field -/

open CategoryTheory AlgebraicGeometry

namespace Q473.CountBridge

universe u

private theorem affine_chart_finite_type {k : Type u} [Field k]
    {R : CommRingCat.{u}} (f : Spec R ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] :
    ∃ _ : Algebra k R, Algebra.FiniteType k R := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  have h : RingHom.FiniteType φ.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  exact ⟨φ.hom.toAlgebra, h⟩

/-- A finite affine open cover with coordinate rings of finite type over the base. -/
theorem exists_finite_affine_charts {k : Type u} [Field k] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType x] [QuasiCompact x] :
    ∃ (ι : Type u) (_ : Finite ι) (R : ι → CommRingCat.{u})
      (f : ∀ i, Spec (R i) ⟶ X),
      (∀ i, IsOpenImmersion (f i)) ∧
      (∀ z : X, ∃ i, z ∈ Set.range (f i)) ∧
      (∀ i, ∃ _ : Algebra k (R i), Algebra.FiniteType k (R i)) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace x
  let 𝒰 := X.affineOpenCover
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun z : X => Set.range (𝒰.f (𝒰.idx z)))
    (fun z => (𝒰.f (𝒰.idx z)).isOpenEmbedding.isOpen_range.mem_nhds (𝒰.covers z))
  refine ⟨↥t, inferInstance, (fun z => 𝒰.X (𝒰.idx z.val)),
    (fun z => 𝒰.f (𝒰.idx z.val)), fun _ => inferInstance, ?_, ?_⟩
  · intro z
    have hz : z ∈ (⊤ : Set X) := trivial
    rw [← ht, Set.mem_iUnion] at hz
    obtain ⟨w, hw⟩ := hz
    obtain ⟨hwt, hzw⟩ := Set.mem_iUnion.mp hw
    exact ⟨⟨w, hwt⟩, hzw⟩
  · intro z
    exact affine_chart_finite_type (𝒰.f (𝒰.idx z.val) ≫ x)

end Q473.CountBridge
