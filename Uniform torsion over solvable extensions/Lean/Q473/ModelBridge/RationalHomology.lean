import Q473.DepthBridge.PullbackModel
import Q473.ModelBridge.Poincare

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {L : Type} [Field L] {B C : AbelianVariety L}

/-- The additive group on Hom is pointwise on every test scheme. -/
def groundSum {I : Type} [Fintype I] (f : I → GroundMap B C) : GroundMap B C where
  app T := AddMonoidHom.mk' (fun x => ∑ i, (f i).app T x) (by
    intro x y
    simp only [map_add, Finset.sum_add_distrib])
  natural := by
    intro S T v x
    change (∑ i, (f i).app S (B.restrict v x)) = C.restrict v (∑ i, (f i).app T x)
    simp only [map_sum, GroundMap.natural]

def groundZero (B C : AbelianVariety L) : GroundMap B C where
  app _ := 0
  natural v _ := (map_zero (C.restrict v)).symm

theorem ground_represented (u : GroundMap B C) :
    RepresentedHom B C (𝟙 _) (u.app (CMBasePoint L)) := by
  let v : B.obj ⟶ C.obj := u.app B.obj (𝟙 B.obj)
  refine ⟨v.left, v.w.trans (Category.comp_id _).symm, ?_⟩
  intro x
  let m : CMBasePoint L ⟶ B.obj := x
  have h := u.natural m (𝟙 B.obj)
  have hm : B.restrict m (𝟙 B.obj) = x := Category.comp_id m
  rw [hm] at h
  exact congrArg (fun a : CMBasePoint L ⟶ C.obj => a.left) h

/-- Additive rational homology. Each statement only concerns morphisms
of abelian varieties over the same field. -/
structure RationalHomology (L : Type) [Field L] where
  H : AbelianVariety L → Type
  [additive : ∀ X, AddCommGroup (H X)]
  [rational : ∀ X, Module ℚ (H X)]
  map : ∀ {X Y}, GroundMap X Y → (H X →ₗ[ℚ] H Y)
  comp : ∀ {X Y Z} (g : GroundMap Y Z) (f : GroundMap X Y) x,
    map (g.comp f) x = map g (map f x)
  sum : ∀ {I : Type} [Fintype I] {X Y} (f : I → GroundMap X Y) x,
    map (groundSum f) x = ∑ i, map (f i) x
  zero : ∀ X Y x, map (groundZero X Y) x = 0
  times : ∀ X n x, map (GroundMap.times X n) x = (n : ℚ) • x

attribute [instance] RationalHomology.additive RationalHomology.rational

variable {K : Type} [Field K] {A : AbelianVariety K}

abbrev geometricStructure (T : Over (Spec (.of (AlgebraicClosure K)))) :
    (Over.map (geometricSpec K).hom).obj T ⟶ geometricSpec K :=
  Over.homMk T.hom rfl

/-- Lift a geometric endomorphism to the actual pullback over the closure. -/
def liftGeometric (P : PullbackModel A (geometricSpec K).hom)
    (a : GeometricEndFamily A) : GroundMap P.variety P.variety where
  app T := (P.eval T).symm.toAddMonoidHom.comp
    ((a.app _ (geometricStructure T)).comp (P.eval T).toAddMonoidHom)
  natural := by
    intro S T u x
    apply (P.eval S).injective
    change P.eval S ((P.eval S).symm (a.app _ (geometricStructure S)
      (P.eval S (P.variety.restrict u x)))) =
      P.eval S (P.variety.restrict u ((P.eval T).symm (a.app _ (geometricStructure T) (P.eval T x))))
    erw [AddEquiv.apply_symm_apply, P.natural, P.natural, AddEquiv.apply_symm_apply]
    have h : (Over.map (geometricSpec K).hom).map u ≫ geometricStructure T =
        geometricStructure S := by
      ext1
      exact u.w
    exact (congrArg (fun p => a.app _ p
      (A.restrict ((Over.map (geometricSpec K).hom).map u) (P.eval T x))) h.symm).trans
        (a.natural _ _ _)

end Q473.ModelBridge
