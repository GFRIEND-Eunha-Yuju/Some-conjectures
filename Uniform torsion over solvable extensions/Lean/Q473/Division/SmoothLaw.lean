import Q473.Division.RestrictedGroup
import Q473.Division.ReducedProduct
import Mathlib.AlgebraicGeometry.Group.Smooth

/-! From a natural commutative law to the group object used in the
smoothness theorem for geometrically reduced group schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Q473.Division.CommutativeLaw
variable {k : Type} [Field k] {Y : Over (Spec (.of k))} (G : CommutativeLaw Y)

def groupAt (T : Over (Spec (.of k))) : GrpCat := by
  letI := G.groupLaw T
  exact GrpCat.of (Multiplicative (T ⟶ Y))

def pull {R T : Over (Spec (.of k))} (f : R ⟶ T) :
    G.groupAt T ⟶ G.groupAt R := by
  letI := G.groupLaw T
  letI := G.groupLaw R
  exact GrpCat.ofHom (MonoidHom.mk'
    (fun x : Multiplicative (T ⟶ Y) => Multiplicative.ofAdd (f ≫ x.toAdd))
    (fun x y => congrArg Multiplicative.ofAdd (G.natural f x.toAdd y.toAdd)))

def presheaf : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat where
  obj T := G.groupAt T.unop
  map v := G.pull v.unop
  map_id T := by
    ext x
    exact congrArg Multiplicative.ofAdd
      (Category.id_comp (Multiplicative.toAdd (show Multiplicative (T.unop ⟶ Y) from x)))
  map_comp f g := by
    ext x
    exact congrArg Multiplicative.ofAdd (Category.assoc g.unop f.unop
      (Multiplicative.toAdd (show Multiplicative (_ ⟶ Y) from x)))

def represented : (G.presheaf ⋙ forget _).RepresentableBy Y where
  homEquiv := Multiplicative.ofAdd
  homEquiv_comp _ _ := rfl

def asGroupObject : GrpObj Y :=
  GrpObj.ofRepresentableBy Y G.presheaf G.represented

theorem smooth [CharZero k] [IsProper Y.hom] [AlgebraicGeometry.IsReduced Y.left]
    (law : CommutativeLaw Y) : Smooth Y.hom := by
  have : GeometricallyReduced Y.hom := geometrically_reduced_of_char_zero Y.hom
  letI : GrpObj (Over.mk Y.hom) := law.asGroupObject
  exact smooth_of_grpObj Y.hom

end Q473.Division.CommutativeLaw

