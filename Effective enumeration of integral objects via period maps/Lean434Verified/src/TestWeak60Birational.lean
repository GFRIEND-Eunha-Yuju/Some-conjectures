import TestSeven54Chow
import Mathlib.AlgebraicGeometry.Birational.Birational

/-! A relatively birational proper morphism is an isomorphism over a
simultaneously dense open. No normality or irreducibility is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
namespace Q478.Weak60
variable {X Y : Scheme.{0}}

theorem iso_window (p : Y ⟶ X) [IsProper p] (h : Scheme.BirationalOver p (𝟙 X)) :
    Surjective p ∧ ∃ W : X.Opens, Dense (W : Set X) ∧ IsIso (p ∣_ W) ∧
      Dense (p ⁻¹' (W : Set X)) := by
  obtain ⟨e,he⟩ := h
  have eq : e.source.ι ≫ p = e.iso.hom ≫ e.target.ι := by
    simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using Eq.symm he
  have ht : DenseRange e.target.ι := by rw [DenseRange, e.target.range_ι]; exact e.dense_target
  have : IsDominant (e.source.ι ≫ p) := by
    rw [eq, isDominant_iff]
    exact ht.comp e.iso.hom.denseRange e.target.ι.continuous
  have := IsDominant.of_comp e.source.ι p
  refine ⟨surjective_of_isDominant_of_isClosed_range p p.isClosedMap.isClosed_range, e.target,
    e.dense_target, ?_⟩
  let D := p ⁻¹ᵁ e.target
  have hle : e.source ≤ D := by
    intro x hx
    change (e.source.ι ≫ p) ⟨x,hx⟩ ∈ e.target
    rw [eq]
    exact (e.iso.hom ⟨x,hx⟩).property
  let k := Y.homOfLE hle
  have hk : k ≫ D.ι = e.source.ι := Y.homOfLE_ι hle
  have hc : k ≫ (p ∣_ e.target) = e.iso.hom := by
    apply (cancel_mono e.target.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hk, eq]
  have : IsClosedImmersion (k ≫ (p ∣_ e.target)) := by rw [hc]; infer_instance
  have := IsClosedImmersion.of_comp k (p ∣_ e.target)
  have : IsDominant k := by
    rw [isDominant_iff, DenseRange, dense_iff_inter_open]
    intro A ha hne
    obtain ⟨_,⟨b,hb,rfl⟩,hy⟩ := dense_iff_inter_open.mp e.dense_source _
      (D.ι.isOpenEmbedding.isOpenMap A ha) (hne.image D.ι)
    refine ⟨b,hb,⟨⟨D.ι b,hy⟩,?_⟩⟩
    apply D.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hk]
    rfl
  have : IsIso k := (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨inferInstance, surjective_of_isDominant_of_isClosed_range k k.isClosedMap.isClosed_range⟩
  have : IsIso (k ≫ (p ∣_ e.target)) := by rw [hc]; infer_instance
  refine ⟨?_, e.dense_source.mono hle⟩
  have hh : IsIso (inv k ≫ k ≫ (p ∣_ e.target)) := by infer_instance
  rwa [IsIso.inv_hom_id_assoc] at hh

#print axioms iso_window
end Q478.Weak60
end
