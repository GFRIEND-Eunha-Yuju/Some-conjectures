import Q473.Division.IsogenyClosedPoints

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {k : Type} [Field k] (A : AbelianVariety k)

def translationMap (x : A.sections (CMBasePoint k)) : A.obj ⟶ A.obj :=
  (show A.sections A.obj from 𝟙 A.obj) +
    A.restrict (Over.homMk A.obj.hom (Category.comp_id _)) x

theorem translationMap_comp (x : A.sections (CMBasePoint k)) {T : Over (Spec (.of k))}
    (u : T ⟶ A.obj) :
    u ≫ translationMap A x = (show T ⟶ A.obj from (show A.sections T from u) +
      A.restrict (Over.homMk T.hom (Category.comp_id _)) x) := by
  let a : A.obj ⟶ CMBasePoint k := Over.homMk A.obj.hom (Category.comp_id _)
  let b : T ⟶ CMBasePoint k := Over.homMk T.hom (Category.comp_id _)
  have eq : u ≫ a = b := by ext1; exact u.w
  have e : A.restrict u (𝟙 A.obj) = u := Category.comp_id u
  change A.restrict u ((show A.sections A.obj from 𝟙 A.obj) + A.restrict a x) =
    (show A.sections T from u) + A.restrict b x
  rw [map_add, e, ← A.restrict_comp, eq]

def groupTranslation (x : A.sections (CMBasePoint k)) : A.obj ≅ A.obj where
  hom := translationMap A x
  inv := translationMap A (-x)
  hom_inv_id := by
    rw [translationMap_comp]
    change (show A.sections A.obj from 𝟙 A.obj) +
      A.restrict (Over.homMk A.obj.hom (Category.comp_id _)) x +
      A.restrict (Over.homMk A.obj.hom (Category.comp_id _)) (-x) = _
    rw [map_neg, add_neg_cancel_right]
  inv_hom_id := by
    rw [translationMap_comp]
    change (show A.sections A.obj from 𝟙 A.obj) +
      A.restrict (Over.homMk A.obj.hom (Category.comp_id _)) (-x) +
      A.restrict (Over.homMk A.obj.hom (Category.comp_id _)) x = _
    rw [map_neg, neg_add_cancel_right]

theorem groupTranslation_apply (x y : A.sections (CMBasePoint k)) :
    (show CMBasePoint k ⟶ A.obj from y) ≫ (groupTranslation A x).hom =
      (show CMBasePoint k ⟶ A.obj from y + x) := by
  change (show CMBasePoint k ⟶ A.obj from y) ≫ translationMap A x = _
  rw [translationMap_comp]
  change y + A.restrict (𝟙 (CMBasePoint k)) x = y + x
  rw [A.restrict_id]

end Q473.Division
