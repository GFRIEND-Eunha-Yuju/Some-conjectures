import Q473.Division.GenericSmooth
import Q473.Division.GroupTranslation
import Q473.CountBridge.SmoothReduced

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {k : Type} [Field k] {B C : AbelianVariety k}

theorem translation_commutes (f : GroundMap B C) (x : B.sections (CMBasePoint k)) :
    (groupTranslation B x).hom ≫ isogenyMap f =
      isogenyMap f ≫ (groupTranslation C (f.app (CMBasePoint k) x)).hom := by
  let p : B.obj ⟶ CMBasePoint k := Over.homMk B.obj.hom (Category.comp_id _)
  have e : f.app B.obj ((show B.sections B.obj from 𝟙 B.obj) + B.restrict p x) =
      f.app B.obj (𝟙 B.obj) + C.restrict p (f.app (CMBasePoint k) x) := by
    rw [map_add, f.natural]
  exact (isogenyMap_app f B.obj _).symm.trans
    (e.trans (translationMap_comp C (f.app (CMBasePoint k) x) (isogenyMap f)).symm)

theorem isogenyMap_proper (f : GroundMap B C) : IsProper (isogenyMap f).left := by
  let : IsProper C.obj.hom := C.proper
  have : IsProper ((isogenyMap f).left ≫ C.obj.hom) := by rw [(isogenyMap f).w]; exact B.proper
  exact IsProper.of_comp _ C.obj.hom

set_option backward.isDefEq.respectTransparency false in
theorem smooth_surjective_map [CharZero k] [IsAlgClosed k]
    [IrreducibleSpace B.obj.left] [IrreducibleSpace C.obj.left] (f : GroundMap B C)
    [Surjective (isogenyMap f).left] : Smooth (isogenyMap f).left := by
  have : Smooth B.obj.hom := B.smooth
  have : Smooth C.obj.hom := C.smooth
  have : AlgebraicGeometry.IsReduced B.obj.left :=
    Q473.CountBridge.reduced_smooth_over_field B.obj.hom
  have : AlgebraicGeometry.IsReduced C.obj.left :=
    Q473.CountBridge.reduced_smooth_over_field C.obj.hom
  have : IsIntegral B.obj.left := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral C.obj.left := isIntegral_of_irreducibleSpace_of_isReduced _
  let u := (isogenyMap f).left
  have : Surjective u := inferInstanceAs (Surjective (isogenyMap f).left)
  have : IsProper u := isogenyMap_proper f
  have : IsLocallyNoetherian C.obj.left := LocallyOfFiniteType.isLocallyNoetherian C.obj.hom
  have : LocallyOfFinitePresentation u := by infer_instance
  have : JacobsonSpace B.obj.left := LocallyOfFiniteType.jacobsonSpace B.obj.hom
  change Smooth u
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro hh
  obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints hh u.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints
    (show (u.smoothLocus : Set B.obj.left).Nonempty from
      ⟨_, generic_smooth_of_dominant C.obj.hom u⟩) u.smoothLocus.2.isLocallyClosed
  let a : B.sections (CMBasePoint k) :=
    Over.homMk (pointOfClosedPoint B.obj.hom x hxc) (pointOfClosedPoint_comp B.obj.hom x hxc)
  let b : B.sections (CMBasePoint k) :=
    Over.homMk (pointOfClosedPoint B.obj.hom y hyc) (pointOfClosedPoint_comp B.obj.hom y hyc)
  let α := groupTranslation B (b-a)
  let β := groupTranslation C (f.app (CMBasePoint k) (b-a))
  have ha : (show CMBasePoint k ⟶ B.obj from a) ≫ α.hom =
      (show CMBasePoint k ⟶ B.obj from b) :=
    (groupTranslation_apply B (b-a) a).trans (show a + (b-a) = b by abel)
  have he := congrArg (fun t : CMBasePoint k ⟶ B.obj => t.left (IsLocalRing.closedPoint k)) ha
  have ex := pointOfClosedPoint_apply B.obj.hom x hxc (IsLocalRing.closedPoint k)
  have ey := pointOfClosedPoint_apply B.obj.hom y hyc (IsLocalRing.closedPoint k)
  have heq : α.hom.left x = y := (congrArg α.hom.left ex.symm).trans (he.trans ey)
  have hc : α.hom.left ≫ u = u ≫ β.hom.left :=
    congrArg (fun t : B.obj ⟶ C.obj => t.left) (translation_commutes f (b-a))
  apply hx
  apply smoothLocus_translated u α.hom.left β.hom.left hc x
  rw [heq]
  exact hy

end Q473.Division
