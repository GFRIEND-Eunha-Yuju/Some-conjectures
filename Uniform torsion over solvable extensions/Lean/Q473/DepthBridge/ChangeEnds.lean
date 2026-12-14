import Q473.DepthBridge.PullbackModel

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.DepthBridge
open Q473.Variety Q473.ModelBridge Q473.Main
namespace PullbackModel

variable {K L : Type} [Field K] [Field L] {A : AbelianVariety K}
  {f : Spec (.of L) ⟶ Spec (.of K)} (B : PullbackModel A f)
  (e : geometricSpec K ≅ (Over.map f).obj (geometricSpec L))
  {S T : Over (Spec (.of K))}

def liftTest (p : T ⟶ geometricSpec K) : Over (Spec (.of L)) :=
  Over.mk ((p ≫ e.hom).left ≫ (geometricSpec L).hom)

def liftArrow (p : T ⟶ geometricSpec K) : liftTest e p ⟶ geometricSpec L :=
  Over.homMk (p ≫ e.hom).left rfl

def liftMap (u : S ⟶ T) (p : T ⟶ geometricSpec K) :
    liftTest e (u ≫ p) ⟶ liftTest e p :=
  Over.homMk u.left (by
    change u.left ≫ (p ≫ e.hom).left ≫ (geometricSpec L).hom =
      ((u ≫ p) ≫ e.hom).left ≫ (geometricSpec L).hom
    simp only [Category.assoc, Over.comp_left])

def testIso (p : T ⟶ geometricSpec K) :
    T ≅ (Over.map f).obj (liftTest e p) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 T.left ≫ ((p ≫ e.hom).left ≫ (geometricSpec L).hom) ≫ f = T.hom
    rw [Category.id_comp, Category.assoc]
    exact (p ≫ e.hom).w)

def alongIso {U V : Over (Spec (.of K))} (X : AbelianVariety K)
    (i : U ≅ V) : X.sections V ≃+ X.sections U where
  toFun := X.restrict i.hom
  invFun := X.restrict i.inv
  left_inv x := by rw [← X.restrict_comp, i.inv_hom_id, X.restrict_id]
  right_inv x := by rw [← X.restrict_comp, i.hom_inv_id, X.restrict_id]
  map_add' := (X.restrict i.hom).map_add

def testEquiv (p : T ⟶ geometricSpec K) :
    B.variety.sections (liftTest e p) ≃+ A.sections T :=
  (B.eval _).trans (alongIso A (testIso e p))

def geometricPoints : B.variety.Points ≃+ A.Points :=
  (B.eval _).trans (alongIso A e)

theorem test_natural (u : S ⟶ T) (p : T ⟶ geometricSpec K)
    (x : B.variety.sections (liftTest e p)) :
    B.testEquiv e (u ≫ p) (B.variety.restrict (liftMap e u p) x) =
      A.restrict u (B.testEquiv e p x) := by
  change A.restrict (testIso e (u ≫ p)).hom (B.eval _ _) =
    A.restrict u (A.restrict (testIso e p).hom (B.eval _ x))
  rw [B.natural, ← A.restrict_comp, ← A.restrict_comp]
  have he : (testIso e (u ≫ p)).hom ≫ (Over.map f).map (liftMap e u p) =
      u ≫ (testIso e p).hom := by
    ext1
    change 𝟙 _ ≫ u.left = u.left ≫ 𝟙 _
    simp
  rw [he]

theorem test_point (x : B.variety.Points) :
    B.testEquiv e (𝟙 _) (B.variety.restrict (liftArrow e (𝟙 _)) x) =
      B.geometricPoints e x := by
  change A.restrict (testIso e (𝟙 _)).hom (B.eval _ _) = A.restrict e.hom (B.eval _ x)
  rw [B.natural, ← A.restrict_comp]
  have he : (testIso e (𝟙 _)).hom ≫ (Over.map f).map (liftArrow e (𝟙 _)) = e.hom := by
    ext1
    change 𝟙 _ ≫ (𝟙 _ ≫ e.hom).left = e.hom.left
    rw [Category.id_comp, Category.id_comp]
  rw [he]

theorem geometric (r : ↥(geometricEndRing B.variety)) :
    (B.geometricPoints e).toAddMonoidHom.comp
      (r.val.comp (B.geometricPoints e).symm.toAddMonoidHom) ∈ geometricEndRing A := by
  obtain ⟨R, hr⟩ := r.property
  let a (T : Over (Spec (.of K))) (p : T ⟶ geometricSpec K) : AddMonoid.End (A.sections T) :=
    (B.testEquiv e p).toAddMonoidHom.comp
      ((R.app _ (liftArrow e p)).comp (B.testEquiv e p).symm.toAddMonoidHom)
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro S T v p x
    obtain ⟨y, rfl⟩ := (B.testEquiv e p).surjective x
    have he : liftMap e v p ≫ liftArrow e p = liftArrow e (v ≫ p) := by
      ext1
      change v.left ≫ (p ≫ e.hom).left = ((v ≫ p) ≫ e.hom).left
      simp only [Over.comp_left, Category.assoc]
    change B.testEquiv e (v ≫ p) (R.app _ (liftArrow e (v ≫ p))
      ((B.testEquiv e (v ≫ p)).symm (A.restrict v (B.testEquiv e p y)))) =
      A.restrict v (B.testEquiv e p (R.app _ (liftArrow e p)
        ((B.testEquiv e p).symm (B.testEquiv e p y))))
    rw [← B.test_natural, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      ← he, R.natural, B.test_natural]
  · apply AddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (B.geometricPoints e).surjective x
    change B.testEquiv e (𝟙 _) (R.app _ (liftArrow e (𝟙 _))
      ((B.testEquiv e (𝟙 _)).symm (B.geometricPoints e y))) =
        B.geometricPoints e (r.val ((B.geometricPoints e).symm (B.geometricPoints e y)))
    rw [AddEquiv.symm_apply_apply, ← B.test_point e y, AddEquiv.symm_apply_apply]
    have h := R.natural (liftArrow e (𝟙 _)) (𝟙 _) y
    rw [Category.comp_id, hr] at h
    rw [h, B.test_point]

end PullbackModel
end Q473.DepthBridge
