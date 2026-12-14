import Q473.Variety.NaturalEnd
import Q473.CountBridge.SmoothReduced
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Descent along the base change to a geometric point. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
namespace Q473.DepthBridge.GeometricDescent

set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] (T : Over (Spec (.of K)))

abbrev cover : Over (Spec (.of K)) :=
  Over.mk (pullback.snd T.hom (geometricSpec K).hom ≫ (geometricSpec K).hom)

def projection : cover T ⟶ T :=
  Over.homMk (pullback.fst _ _) pullback.condition

def scalar : cover T ⟶ geometricSpec K :=
  Over.homMk (pullback.snd _ _) rfl

theorem effective : EffectiveEpi (projection T).left := by
  have : Surjective (geometricSpec K).hom := by
    refine ⟨fun y => ⟨(show PrimeSpectrum (AlgebraicClosure K) from ⟨⊥, inferInstance⟩), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum K) _ _
  have : Flat (geometricSpec K).hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    exact Flat.SpecMap_iff.mpr (.of_isField (Field.toIsField K) _)
  have : QuasiCompact (geometricSpec K).hom := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    infer_instance
  change EffectiveEpi (pullback.fst T.hom (geometricSpec K).hom)
  infer_instance

theorem cancel {Y : Over (Spec (.of K))} {f g : T ⟶ Y}
    (h : projection T ≫ f = projection T ≫ g) : f = g := by
  have := effective T
  ext1
  apply (cancel_epi (projection T).left).mp
  exact congrArg (fun z : cover T ⟶ Y => z.left) h

variable {T} {A : AbelianVariety K}

/-- Test equality on closed points of the smooth geometric base change.
The target is defined over the original field. -/
theorem cover_ext [Smooth T.hom] (f g : cover T ⟶ A.obj)
    (h : ∀ u : geometricSpec K ⟶ cover T, u ≫ scalar T = 𝟙 _ → u ≫ f = u ≫ g) :
    f = g := by
  let p : (cover T).left ⟶ Spec (.of (AlgebraicClosure K)) := (scalar T).left
  have : Smooth p := by
    change Smooth (pullback.snd T.hom (geometricSpec K).hom)
    infer_instance
  have : IsProper A.obj.hom := A.proper
  have : AlgebraicGeometry.IsReduced (cover T).left :=
    Q473.CountBridge.reduced_smooth_over_field p
  have : JacobsonSpace (cover T).left := LocallyOfFiniteType.jacobsonSpace p
  ext1
  refine ext_of_fromSpecResidueField_eq f.left g.left A.obj.hom
    (Set.univ ∩ closedPoints (cover T).left) ?_ ?_ (f.w.trans g.w.symm)
  · rw [dense_iff_closure_eq, JacobsonSpace.closure_inter_closedPoints_eq_closure
      isOpen_univ.isLocallyClosed, closure_univ]
  · intro z hz
    have hc : IsClosed {z} := hz.2
    let u : geometricSpec K ⟶ cover T := Over.homMk (pointOfClosedPoint p z hc) (by
      change pointOfClosedPoint p z hc ≫ p ≫ (geometricSpec K).hom = _
      rw [← Category.assoc, pointOfClosedPoint_comp, Category.id_comp])
    have hu : u ≫ scalar T = 𝟙 _ := by
      ext1
      exact pointOfClosedPoint_comp p z hc
    have he : pointOfClosedPoint p z hc ≫ f.left = pointOfClosedPoint p z hc ≫ g.left :=
      congrArg (fun v : geometricSpec K ⟶ A.obj => v.left) (h u hu)
    rw [← cancel_epi (Spec.map (residueFieldIsoBase p z hc).hom)]
    simpa only [pointOfClosedPoint, Category.assoc] using he

theorem endPoints_injective (A : AbelianVariety K) : Function.Injective A.endPoints := by
  intro e f h
  have : Smooth A.obj.hom := A.smooth
  apply A.endMorphism_injective
  apply cancel A.obj
  apply cover_ext (A := A)
  intro u _
  rw [← Category.assoc, ← Category.assoc]
  have he : e.val (geometricSpec K) (u ≫ projection A.obj) =
      f.val (geometricSpec K) (u ≫ projection A.obj) :=
    DFunLike.congr_fun h (u ≫ projection A.obj)
  rw [A.endMorphism_apply, A.endMorphism_apply] at he
  exact he

end Q473.DepthBridge.GeometricDescent
