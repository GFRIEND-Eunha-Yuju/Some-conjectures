import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.CountBridge

universe u
noncomputable section

variable {S B A W Y : Scheme.{u}}

/-- The relative Weil restriction of the constant family over the cover. -/
abbrev WeilRepresentation (π : A ⟶ B) (β : B ⟶ S) (y : Y ⟶ S) (w : W ⟶ B) :=
  yoneda.obj (Over.mk w) ≅
    (Over.pullback π ⋙ Over.map (π ≫ β)).op ⋙ yoneda.obj (Over.mk y)

def overArrowEquiv {X Z : Scheme.{u}} (x : X ⟶ S) (z : Z ⟶ S) :
    {f : X ⟶ Z // f ≫ z = x} ≃ (Over.mk x ⟶ Over.mk z) where
  toFun f := Over.homMk f.val f.property
  invFun f := ⟨f.left, Over.w f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating the representing isomorphism at an arbitrary base point. -/
def weilFiberEquiv {π : A ⟶ B} {β : B ⟶ S} {y : Y ⟶ S} {w : W ⟶ B}
    (e : WeilRepresentation π β y w) {T : Scheme.{u}} (b : T ⟶ B) :
    {f : T ⟶ W // f ≫ w = b} ≃
      {g : pullback b π ⟶ Y // g ≫ y = pullback.snd b π ≫ π ≫ β} :=
  (overArrowEquiv b w).trans
    ((e.app (Opposite.op (Over.mk b))).toEquiv.trans
      (overArrowEquiv (pullback.snd b π ≫ π ≫ β) y).symm)

/-- Transport of morphisms over a fixed base along an isomorphism of sources. -/
def sourceIsoEquiv {X Z : Scheme.{u}} {x : X ⟶ S} {z : Z ⟶ S}
    (ι : X ≅ Z) (hι : ι.hom ≫ z = x) (y : Y ⟶ S) :
    {a : X ⟶ Y // a ≫ y = x} ≃ {g : Z ⟶ Y // g ≫ y = z} where
  toFun a := ⟨ι.inv ≫ a.val, by
    rw [Category.assoc, a.property, ← hι, Iso.inv_hom_id_assoc]⟩
  invFun g := ⟨ι.hom ≫ g.val, by rw [Category.assoc, g.property, hι]⟩
  left_inv a := Subtype.ext (Iso.hom_inv_id_assoc ι a.val)
  right_inv g := Subtype.ext (Iso.inv_hom_id_assoc ι g.val)

/-- The fibre of the representing scheme over a rational point, with an affine
    presentation of the pulled-back cover as a scheme over the ground ring. -/
def weilRingFiberEquiv {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {π : A ⟶ B} {β : B ⟶ Spec (CommRingCat.of k)}
    {y : Y ⟶ Spec (CommRingCat.of k)} {w : W ⟶ B}
    (e : WeilRepresentation π β y w) (b : Spec (CommRingCat.of k) ⟶ B)
    (ι : Spec (CommRingCat.of R) ≅ pullback b π)
    (hι : ι.hom ≫ pullback.snd b π ≫ π ≫ β = Spec.algebraMap k R) :
    {a : Spec (CommRingCat.of R) ⟶ Y // a ≫ y = Spec.algebraMap k R} ≃
      {f : Spec (CommRingCat.of k) ⟶ W // f ≫ w = b} :=
  (sourceIsoEquiv ι hι y).trans (weilFiberEquiv e b).symm

/-- At a section of the base the two ways of giving the ground-ring
    structure on the pulled-back cover agree. -/
theorem weilFiberStructure {π : A ⟶ B} {β : B ⟶ S}
    {b : S ⟶ B} (hb : b ≫ β = 𝟙 S) :
    pullback.snd b π ≫ π ≫ β = pullback.fst b π := by
  rw [← pullback.condition_assoc, hb, Category.comp_id]

end
end Q473.CountBridge
