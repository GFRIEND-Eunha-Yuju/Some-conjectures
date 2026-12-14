import Q473.DepthBridge.GeometricGalois
import Q473.DepthBridge.ReducedPair
import Q473.DepthBridge.ConjugateGeom

/-! The descent relation on the self-pullback of the geometric cover. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.ModelBridge
namespace Q473.DepthBridge.GeometricDescent

set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {A : AbelianVariety K}
  (F : GeometricEndFamily A) (hi : Invariant F)

include hi

private theorem agreement_over_field {L : Type} [Field L]
    (a b : Spec (.of L) ⟶ (cover A.obj).left)
    (h : a ≫ (projection A.obj).left = b ≫ (projection A.obj).left) :
    a ≫ (universal F).left = b ≫ (universal F).left := by
  have ht : a ≫ (cover A.obj).hom = b ≫ (cover A.obj).hom := by
    rw [← (projection A.obj).w, ← Category.assoc, h, Category.assoc]
  let T := Over.mk (a ≫ (cover A.obj).hom)
  let u : T ⟶ cover A.obj := Over.homMk a rfl
  let v : T ⟶ cover A.obj := Over.homMk b ht.symm
  obtain ⟨σ, hs⟩ := conjugate_geom (K := K) (L := L)
    (a ≫ (scalar A.obj).left) (b ≫ (scalar A.obj).left) (by
      rw [Category.assoc, Category.assoc, (scalar A.obj).w, ht])
  have huv : u ≫ projection A.obj = v ≫ projection A.obj := by ext1; exact h
  have hσ : u ≫ scalar A.obj ≫ specAction σ = v ≫ scalar A.obj := by
    rw [← Category.assoc]
    ext1
    exact hs
  exact congrArg (fun t : T ⟶ A.obj => t.left) (agree F hi u v huv σ hσ)

variable [CharZero K]

/-- The kernel pair need not be of finite type. Testing at every residue
field, including the non-closed points, suffices on this reduced scheme. -/
theorem kernel_agreement :
    let p := (projection A.obj).left
    pullback.fst p p ≫ (universal F).left = pullback.snd p p ≫ (universal F).left := by
  let p := (projection A.obj).left
  have : Smooth A.obj.hom := A.smooth
  have : IsProper A.obj.hom := A.proper
  have : AlgebraicGeometry.IsReduced (pullback p p) := reduced_geo_pair A.obj.hom
  have eq : (universal F).left ≫ A.obj.hom = p ≫ A.obj.hom :=
    (universal F).w.trans (projection A.obj).w.symm
  refine ext_of_fromSpecResidueField_eq (pullback.fst p p ≫ (universal F).left)
    (pullback.snd p p ≫ (universal F).left) A.obj.hom Set.univ dense_univ ?_ ?_
  · intro z _
    let t := (pullback p p).fromSpecResidueField z
    rw [← Category.assoc, ← Category.assoc]
    exact agreement_over_field F hi (L := (pullback p p).residueField z)
      (t ≫ pullback.fst p p) (t ≫ pullback.snd p p) (by
        rw [Category.assoc, Category.assoc, pullback.condition])
  · rw [Category.assoc, Category.assoc, eq, pullback.condition_assoc]

theorem descend :
    ∃ u : A.obj ⟶ A.obj, projection A.obj ≫ u = universal F := by
  let p := (projection A.obj).left
  have : EffectiveEpi p := effective A.obj
  obtain ⟨g,hg⟩ := IsRegularEpi.exists_of_isKernelPair p (IsPullback.of_hasPullback _ _)
    (universal F).left (kernel_agreement F hi)
  have hw : g ≫ A.obj.hom = A.obj.hom := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hg, (universal F).w]
    exact (projection A.obj).w.symm
  refine ⟨Over.homMk g hw, ?_⟩
  ext1
  exact hg

end Q473.DepthBridge.GeometricDescent
