import Q473.Division.IsogenyClosedPoints

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {k : Type} [Field k] {B C : AbelianVariety k}

def rationalSupport (A : AbelianVariety k) (x : A.sections (CMBasePoint k)) : A.obj.left :=
  (show CMBasePoint k ⟶ A.obj from x).left (IsLocalRing.closedPoint k)

theorem rationalSupport_app (f : GroundMap B C) (x : B.sections (CMBasePoint k)) :
    rationalSupport C (f.app (CMBasePoint k) x) = (isogenyMap f).left (rationalSupport B x) := by
  rw [isogenyMap_app]
  rfl

variable [IsAlgClosed k]

/-- On a closed fibre of a morphism of varieties over an algebraically closed
field, nonemptiness is equivalent to the existence of a rational point. -/
theorem rationalSupport_range (f : GroundMap B C) (y : C.sections (CMBasePoint k)) :
    rationalSupport C y ∈ Set.range (isogenyMap f).left ↔ y ∈ (f.app (CMBasePoint k)).range := by
  have : IsProper B.obj.hom := B.proper
  have : IsProper C.obj.hom := C.proper
  have : JacobsonSpace B.obj.left := LocallyOfFiniteType.jacobsonSpace B.obj.hom
  constructor
  · rintro ⟨u,hu⟩
    let p : CMBasePoint k ⟶ C.obj := y
    have hc : IsClosed {rationalSupport C y} :=
      (pointEquivClosedPoint C.obj.hom ⟨p.left, p.w⟩).property
    have hne : ((isogenyMap f).left ⁻¹' {rationalSupport C y}).Nonempty := ⟨u, hu⟩
    obtain ⟨w, hw, hclosed⟩ := nonempty_inter_closedPoints hne
      (hc.preimage (isogenyMap f).left.continuous).isLocallyClosed
    change IsClosed {w} at hclosed
    let x : B.sections (CMBasePoint k) := Over.homMk (pointOfClosedPoint B.obj.hom w hclosed)
      (pointOfClosedPoint_comp B.obj.hom w hclosed)
    have ex : rationalSupport B x = w :=
      pointOfClosedPoint_apply B.obj.hom w hclosed (IsLocalRing.closedPoint k)
    let q : CMBasePoint k ⟶ C.obj := f.app (CMBasePoint k) x
    refine ⟨x, ?_⟩
    change q = p
    ext1
    exact ext_of_apply_closedPoint_eq C.obj.hom q.w p.w ((rationalSupport_app f x).trans
      ((congrArg (isogenyMap f).left ex).trans hw))
  · rintro ⟨x, rfl⟩
    exact ⟨_,(rationalSupport_app f x).symm⟩

theorem surjective_of_points (f : GroundMap B C) (hs : Function.Surjective (f.app (CMBasePoint k))) :
    Surjective (isogenyMap f).left := by
  have : IsProper C.obj.hom := C.proper
  have : IsProper ((isogenyMap f).left ≫ C.obj.hom) := by rw [(isogenyMap f).w]; exact B.proper
  have : IsProper (isogenyMap f).left := IsProper.of_comp _ C.obj.hom
  have : JacobsonSpace C.obj.left := LocallyOfFiniteType.jacobsonSpace C.obj.hom
  rw [AlgebraicGeometry.surjective_iff, ← Set.range_eq_univ]
  by_contra hn
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    (isogenyMap f).left.isClosedMap.isClosed_range.isOpen_compl.isLocallyClosed
  let y : C.sections (CMBasePoint k) :=
    Over.homMk (pointOfClosedPoint C.obj.hom z hc) (pointOfClosedPoint_comp C.obj.hom z hc)
  have h := (rationalSupport_range f y).mpr (hs y)
  rw [show rationalSupport C y = z from pointOfClosedPoint_apply C.obj.hom z hc _] at h
  exact hz h

end Q473.Division
