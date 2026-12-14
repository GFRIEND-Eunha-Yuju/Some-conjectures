import Q473.DepthBridge.GeometricGalois

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.ModelBridge
namespace Q473.DepthBridge.GeometricDescent

set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {A : AbelianVariety K} (F : GeometricEndFamily A)
  (u : A.obj ⟶ A.obj) (hu : projection A.obj ≫ u = universal F)

include hu in
theorem postcompose_eq {T : Over (Spec (.of K))} (p : T ⟶ geometricSpec K)
    (x : A.sections T) : A.postcompose u T x = F.app T p x := by
  have h := congrArg (fun y => lift (A := A) p x ≫ y) hu
  rw [← Category.assoc, lift_projection, evaluate_lift] at h
  exact h

private theorem postcompose_natural {S T : Over (Spec (.of K))} (v : S ⟶ T)
    (x : A.sections T) :
    A.restrict v (A.postcompose u T x) = A.postcompose u S (A.restrict v x) :=
  (Category.assoc v (show T ⟶ A.obj from x) u).symm

include hu in
/-- Pulling arbitrary test schemes back to the cover detects additivity,
including on nonreduced schemes. -/
theorem additive : A.IsAdditiveMorphism u := by
  intro T x y
  have inj : Function.Injective (A.restrict (projection T)) := by
    intro f g h
    exact cancel T (f := f) (g := g) h
  apply inj
  rw [map_add, postcompose_natural, postcompose_natural, postcompose_natural, map_add,
    postcompose_eq F u hu (scalar T), postcompose_eq F u hu (scalar T),
    postcompose_eq F u hu (scalar T), map_add]

include hu in
theorem realizes : ∃ e : A.NaturalEnd, A.endPoints e = F.app (geometricSpec K) (𝟙 _) := by
  refine ⟨A.ofMorphism u (additive F u hu), ?_⟩
  exact AddMonoidHom.ext fun x => postcompose_eq F u hu (𝟙 _) x

end Q473.DepthBridge.GeometricDescent
