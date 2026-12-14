import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.Algebra.Equiv

open CategoryTheory AlgebraicGeometry

namespace Q473.CountBridge

universe u

variable {k L F : Type u} [CommRing k] [CommRing L] [CommRing F]
  [Algebra k L] [Algebra k F] {Y : Scheme.{u}}

private theorem specPoint_base (e : L ≃ₐ[k] F) :
    Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ Spec.algebraMap k L =
      Spec.algebraMap k F := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of F => Spec.map f)
  ext x
  exact e.commutes x

private theorem specPoint_cancel (e : L ≃ₐ[k] F) :
    Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) = 𝟙 (Spec (CommRingCat.of L)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg (fun f : CommRingCat.of L ⟶ CommRingCat.of L => Spec.map f)
  ext x
  exact e.symm_apply_apply x

/-- Transport points over the fixed base scheme along a base-algebra equivalence. -/
noncomputable def specPointEquiv (e : L ≃ₐ[k] F) (y : Y ⟶ Spec (CommRingCat.of k)) :
    {a : Spec (CommRingCat.of L) ⟶ Y // a ≫ y = Spec.algebraMap k L} ≃
    {a : Spec (CommRingCat.of F) ⟶ Y // a ≫ y = Spec.algebraMap k F} where
  toFun a := ⟨Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ a.val, by
    rw [Category.assoc, a.property, specPoint_base e]⟩
  invFun a := ⟨Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫ a.val, by
    rw [Category.assoc, a.property, specPoint_base e.symm]⟩
  left_inv a := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ a.val) = a.val
    rw [← Category.assoc, specPoint_cancel e, Category.id_comp]
  right_inv a := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫ a.val) = a.val
    have cancel := specPoint_cancel e.symm
    rw [AlgEquiv.symm_symm] at cancel
    rw [← Category.assoc, cancel, Category.id_comp]

end Q473.CountBridge
