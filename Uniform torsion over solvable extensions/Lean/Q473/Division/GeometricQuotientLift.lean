import Q473.Division.IsogenyClosedPoints
import Q473.DepthBridge.GeometricDetection
import Q473.DepthBridge.BinaryScheme

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {K : Type} [Field K] {A B D : AbelianVariety K}

/-- A surjective morphism lifts geometric points by choosing a closed point
of the fibre over the specified algebraically closed field. -/
theorem surjective_geometric (f : GroundMap A B) [Surjective (isogenyMap f).left]
    [LocallyOfFiniteType (isogenyMap f).left] : Function.Surjective f.pts := by
  intro y
  let v : geometricSpec K ⟶ B.obj := y
  let q := (isogenyMap f).left
  have : Surjective q := inferInstanceAs (Surjective (isogenyMap f).left)
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (isogenyMap f).left)
  let a := pullback.fst q v.left
  let b : pullback q v.left ⟶ Spec (.of (AlgebraicClosure K)) := pullback.snd q v.left
  have : Surjective b := inferInstanceAs (Surjective (pullback.snd q v.left))
  have : LocallyOfFiniteType b := inferInstanceAs (LocallyOfFiniteType (pullback.snd q v.left))
  have : JacobsonSpace ↥(pullback q v.left) := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨x,_⟩ := b.surjective (IsLocalRing.closedPoint (AlgebraicClosure K))
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set ↥(pullback q v.left)).Nonempty from ⟨x,trivial⟩)
    isOpen_univ.isLocallyClosed
  let p := pointOfClosedPoint b z hz
  have hp : p ≫ b = 𝟙 _ := pointOfClosedPoint_comp b z hz
  have e : (p ≫ a) ≫ (isogenyMap f).left = v.left := by
    erw [Category.assoc, show a ≫ (isogenyMap f).left = b ≫ v.left from pullback.condition,
      ← Category.assoc, hp, Category.id_comp]
  have e' : (p ≫ a) ≫ A.obj.hom = (geometricSpec K).hom := by
    erw [← (isogenyMap f).w, ← Category.assoc, e, v.w]
  let u : geometricSpec K ⟶ A.obj := Over.homMk (p ≫ a) e'
  refine ⟨u, (isogenyMap_app f (geometricSpec K) u).trans ?_⟩
  change u ≫ isogenyMap f = v
  ext1
  exact e

open GeometricDescent

theorem geometric_test {T : Over (Spec (.of K))} [Smooth T.hom] (x y : D.sections T)
    (h : ∀ z : geometricSpec K ⟶ T, D.restrict z x = D.restrict z y) : x = y := by
  change (show T ⟶ D.obj from x) = (show T ⟶ D.obj from y)
  apply GeometricDescent.cancel T
  apply cover_ext (A := D)
  intro u _
  rw [← Category.assoc, ← Category.assoc]
  exact h (u ≫ projection T)

def quotientSection (u : B.obj ⟶ D.obj) (T : Over (Spec (.of K))) (x : B.sections T) :
    D.sections T := (show T ⟶ B.obj from x) ≫ u

theorem quotientSection_natural (u : B.obj ⟶ D.obj) {S T : Over (Spec (.of K))}
    (v : S ⟶ T) (x : B.sections T) :
    D.restrict v (quotientSection u T x) = quotientSection u S (B.restrict v x) :=
  (Category.assoc v (show T ⟶ B.obj from x) u).symm

/-- Additivity on geometric points implies additivity on arbitrary tests
by comparing the two universal sections on a smooth product. -/
theorem quotientSection_add (u : B.obj ⟶ D.obj)
    (h : ∀ x y : B.Points, quotientSection u (geometricSpec K) (x+y) =
      quotientSection u (geometricSpec K) x + quotientSection u (geometricSpec K) y)
    (T : Over (Spec (.of K))) (x y : B.sections T) :
    quotientSection u T (x+y) = quotientSection u T x + quotientSection u T y := by
  let : Smooth B.obj.hom := B.smooth
  let : Smooth (productObject B B).hom := by
    change Smooth (pullback.fst B.obj.hom B.obj.hom ≫ B.obj.hom)
    infer_instance
  let p : B.sections (productObject B B) := productFirst B B
  let q : B.sections (productObject B B) := productSecond B B
  have he : quotientSection u (productObject B B) (p+q) =
      quotientSection u (productObject B B) p + quotientSection u (productObject B B) q := by
    apply geometric_test
    intro z
    rw [map_add, quotientSection_natural, quotientSection_natural,
      quotientSection_natural, map_add, h]
  obtain ⟨v,hv⟩ := (productEquiv B B T).surjective (x,y)
  have hp : B.restrict v p = x := congrArg Prod.fst hv
  have hq : B.restrict v q = y := congrArg Prod.snd hv
  have e := congrArg (D.restrict v) he
  simpa only [quotientSection_natural, map_add, hp, hq] using e

end Q473.Division
