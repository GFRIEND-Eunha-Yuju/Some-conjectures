import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency.types false

theorem affine_neighborhood {X Y : Scheme.{u}} {F : Type u} [Field F]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (z : Spec (CommRingCat.of F) ⟶ X) :
    ∃ (R A : CommRingCat.{u}) (i : Spec A ⟶ X) (j : Spec R ⟶ Y) (φ : R ⟶ A),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ RingHom.FiniteType φ.hom ∧
      i ≫ f = Spec.map φ ≫ j ∧ ∃ y : Spec (CommRingCat.of F) ⟶ Spec A, y ≫ i = z := by
  let t : Spec (CommRingCat.of F) := default
  obtain ⟨U, hU, ht, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y) (U := ⊤) (x := f (z t)) (by simp)
  obtain ⟨V, hV, hv, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (U := f ⁻¹ᵁ U) (x := z t) ht
  have h : V ≤ f ⁻¹ᵁ U := hVU
  have hz : Set.range z ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x t]
    exact hv
  exact ⟨Γ(Y, U), Γ(X, V), hV.fromSpec, hU.fromSpec, f.appLE U V h,
    inferInstance, inferInstance, f.finiteType_appLE hU hV h,
    (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV h).symm,
    IsOpenImmersion.lift hV.fromSpec z hz, IsOpenImmersion.lift_fac hV.fromSpec z hz⟩

#print axioms affine_neighborhood
end Bridge434.Cech
