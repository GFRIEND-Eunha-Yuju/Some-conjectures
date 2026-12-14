import Mathlib

/-! An abelian variety presented by its representable functor of points. -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Q473.Variety

/-- A smooth proper geometrically connected commutative group scheme.
The group law is given on all test schemes, naturally under pullback.
By Yoneda these are precisely the axioms of a commutative group object. -/
structure AbelianVariety (K : Type) [Field K] where
  obj : Over (Spec (.of K))
  smooth : Smooth obj.hom
  proper : IsProper obj.hom
  connected : GeometricallyConnected obj.hom
  dim : ℕ
  dim_eq : topologicalKrullDim obj.left = dim
  groupLaw : ∀ T : Over (Spec (.of K)), AddCommGroup (T ⟶ obj)
  natural : ∀ {S T : Over (Spec (.of K))} (u : S ⟶ T) (x y : T ⟶ obj),
    letI := groupLaw T
    letI := groupLaw S
    u ≫ (x + y) = (u ≫ x) + (u ≫ y)

namespace AbelianVariety

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- Points with values in a test scheme over the ground field. -/
def sections (T : Over (Spec (.of K))) := T ⟶ A.obj

instance (T : Over (Spec (.of K))) : AddCommGroup (A.sections T) :=
  A.groupLaw T

/-- Contravariance of sections, as a homomorphism of abelian groups. -/
def restrict {S T : Over (Spec (.of K))} (u : S ⟶ T) :
    A.sections T →+ A.sections S :=
  AddMonoidHom.mk' (fun x => u ≫ (show T ⟶ A.obj from x))
    (fun x y => A.natural u x y)

@[simp] theorem restrict_id (T : Over (Spec (.of K))) (x : A.sections T) :
    A.restrict (𝟙 T) x = x :=
  Category.id_comp (show T ⟶ A.obj from x)

theorem restrict_comp {R S T : Over (Spec (.of K))} (u : R ⟶ S) (v : S ⟶ T)
    (x : A.sections T) : A.restrict (u ≫ v) x = A.restrict u (A.restrict v x) :=
  Category.assoc u v (show T ⟶ A.obj from x)

end AbelianVariety
end Q473.Variety
