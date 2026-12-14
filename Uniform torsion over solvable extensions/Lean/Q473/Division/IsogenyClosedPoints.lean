import Q473.DepthBridge.GroundMap
import Q473.Variety.CM

/-! Finite surjections of abelian varieties over an algebraically closed field. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {k : Type} [Field k] {B C : AbelianVariety k}

/-- The morphism represented by a natural transformation of group functors. -/
def isogenyMap (f : GroundMap B C) : B.obj ⟶ C.obj :=
  f.app B.obj (𝟙 B.obj)

theorem isogenyMap_app (f : GroundMap B C) (T : Over (Spec (.of k))) (x : B.sections T) :
    f.app T x = (show T ⟶ B.obj from x) ≫ isogenyMap f := by
  let v : T ⟶ B.obj := x
  have he := f.natural v (𝟙 B.obj)
  have hx : B.restrict v (𝟙 B.obj) = x := Category.comp_id v
  rw [hx] at he
  exact he

private def isogenySupport (A : AbelianVariety k) (x : A.sections (CMBasePoint k)) : A.obj.left :=
  (show CMBasePoint k ⟶ A.obj from x).left (IsLocalRing.closedPoint k)

private theorem isogenySupport_app (f : GroundMap B C) (x : B.sections (CMBasePoint k)) :
    isogenySupport C (f.app (CMBasePoint k) x) = (isogenyMap f).left (isogenySupport B x) := by
  rw [isogenyMap_app]
  rfl

variable [IsAlgClosed k]

private theorem isogenySupport_injective (A : AbelianVariety k) :
    Function.Injective (isogenySupport A) := by
  have : IsProper A.obj.hom := A.proper
  intro x y h
  change (show CMBasePoint k ⟶ A.obj from x) = (show CMBasePoint k ⟶ A.obj from y)
  ext1
  exact ext_of_apply_closedPoint_eq A.obj.hom
    (show CMBasePoint k ⟶ A.obj from x).w (show CMBasePoint k ⟶ A.obj from y).w h

/-- Closed points lift under a surjection. The kernel embeds into the
finite topological fibre over the zero section. -/
theorem isogeny_closed_points (f : GroundMap B C) [IsFinite (isogenyMap f).left]
    [Surjective (isogenyMap f).left] :
    Function.Surjective (f.app (CMBasePoint k)) ∧ Finite (f.app (CMBasePoint k)).ker := by
  have : IsProper B.obj.hom := B.proper
  have : IsProper C.obj.hom := C.proper
  have : JacobsonSpace B.obj.left := LocallyOfFiniteType.jacobsonSpace B.obj.hom
  constructor
  · intro y
    let p : CMBasePoint k ⟶ C.obj := y
    have hc : IsClosed {isogenySupport C y} :=
      (pointEquivClosedPoint C.obj.hom ⟨p.left, p.w⟩).property
    obtain ⟨u, hu⟩ := (isogenyMap f).left.surjective (isogenySupport C y)
    have hne : ((isogenyMap f).left ⁻¹' {isogenySupport C y}).Nonempty := ⟨u, hu⟩
    obtain ⟨w, hw, hclosed⟩ := nonempty_inter_closedPoints hne
      (hc.preimage (isogenyMap f).left.continuous).isLocallyClosed
    change IsClosed {w} at hclosed
    let x : B.sections (CMBasePoint k) := Over.homMk (pointOfClosedPoint B.obj.hom w hclosed)
      (pointOfClosedPoint_comp B.obj.hom w hclosed)
    have ex : isogenySupport B x = w :=
      pointOfClosedPoint_apply B.obj.hom w hclosed (IsLocalRing.closedPoint k)
    exact ⟨x, isogenySupport_injective C ((isogenySupport_app f x).trans
      ((congrArg (isogenyMap f).left ex).trans hw))⟩
  · have hf := (isogenyMap f).left.finite_preimage_singleton (isogenySupport C 0)
    have := hf.to_subtype
    let i : (f.app (CMBasePoint k)).ker → ↥((isogenyMap f).left ⁻¹' {isogenySupport C 0}) :=
      fun x => ⟨isogenySupport B x.val, by
        change (isogenyMap f).left (isogenySupport B x.val) = isogenySupport C 0
        rw [← isogenySupport_app, show f.app (CMBasePoint k) x.val = 0 from x.property]⟩
    exact Finite.of_injective i fun _ _ e =>
      Subtype.ext (isogenySupport_injective B (congrArg Subtype.val e))

end Q473.Division
