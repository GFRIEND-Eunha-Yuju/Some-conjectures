import Q473.Variety.Points
import Q473.Variety.CM

/-! Points of an abelian variety over an algebraically closed base. -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Q473.Variety.AbelianVariety

/-- The structural morphism of the geometric point is an isomorphism
when the base field is algebraically closed. -/
private def closedBaseIso (F : Type) [Field F] [IsAlgClosed F] :
    geometricSpec F ≅ CMBasePoint F := by
  let e : CommRingCat.of F ≅ CommRingCat.of (AlgebraicClosure F) :=
    (RingEquiv.ofBijective (algebraMap F (AlgebraicClosure F))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).toCommRingCatIso
  let i : Spec (.of (AlgebraicClosure F)) ≅ Spec (.of F) :=
    { hom := Spec.map e.hom
      inv := Spec.map e.inv
      hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }
  exact Over.isoMk i (Category.comp_id (geometricSpec F).hom)

variable {F : Type} [Field F] [IsAlgClosed F] (B : AbelianVariety F)

/-- Pullback identifies base-field points with geometric points. -/
def closedBaseEquiv : B.sections (CMBasePoint F) ≃+ B.Points where
  toFun := B.restrict (closedBaseIso F).hom
  invFun := B.restrict (closedBaseIso F).inv
  left_inv x := by
    rw [← restrict_comp, Iso.inv_hom_id, restrict_id]
  right_inv x := by
    rw [← restrict_comp, Iso.hom_inv_id, restrict_id]
  map_add' := (B.restrict (closedBaseIso F).hom).map_add

/-- Surjectivity of multiplication descends along the canonical equivalence. -/
theorem closedBase_divisible (n : ℕ)
    (h : Function.Surjective (fun x : B.Points => n • x)) :
    Function.Surjective (fun x : B.sections (CMBasePoint F) => n • x) := by
  intro x
  obtain ⟨y, hy⟩ := h (B.closedBaseEquiv x)
  refine ⟨B.closedBaseEquiv.symm y, ?_⟩
  apply B.closedBaseEquiv.injective
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  exact hy

end Q473.Variety.AbelianVariety
