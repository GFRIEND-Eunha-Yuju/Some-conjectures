import Q473.Division.IsogenyClosedPoints
import Mathlib.Topology.KrullDimension

/-! Positive dimension forces infinitely many points over an algebraically closed field. -/
open CategoryTheory AlgebraicGeometry Q473.Variety
namespace Q473.Division

theorem infinite_closed_points {k : Type} [Field k] [IsAlgClosed k]
    (B : AbelianVariety k) (h : 0 < B.dim) : Infinite (B.sections (CMBasePoint k)) := by
  apply not_finite_iff_infinite.mp
  intro hfin
  have : IsProper B.obj.hom := B.proper
  have : JacobsonSpace B.obj.left := LocallyOfFiniteType.jacobsonSpace B.obj.hom
  let p (x : B.sections (CMBasePoint k)) : B.obj.left :=
    (show CMBasePoint k ⟶ B.obj from x).left (IsLocalRing.closedPoint k)
  have hc (x : B.sections (CMBasePoint k)) : IsClosed {p x} := by
    let u : CMBasePoint k ⟶ B.obj := x
    exact (pointEquivClosedPoint B.obj.hom ⟨u.left, u.w⟩).property
  have hr : IsClosed (Set.range p) := by
    rw [← Set.iUnion_singleton_eq_range]
    exact isClosed_iUnion_of_finite hc
  have hs : Function.Surjective p := by
    intro z
    change z ∈ Set.range p
    by_contra hz
    have hn : (Set.range p)ᶜ.Nonempty := ⟨z, hz⟩
    obtain ⟨w, hw, hcw⟩ := nonempty_inter_closedPoints hn hr.isOpen_compl.isLocallyClosed
    let x : B.sections (CMBasePoint k) := Over.homMk (pointOfClosedPoint B.obj.hom w hcw)
      (pointOfClosedPoint_comp B.obj.hom w hcw)
    exact hw ⟨x, pointOfClosedPoint_apply B.obj.hom w hcw (IsLocalRing.closedPoint k)⟩
  have : Finite B.obj.left := Finite.of_surjective p hs
  have : T1Space B.obj.left := by
    constructor
    intro z
    obtain ⟨x, rfl⟩ := hs z
    exact hc x
  have hd := topologicalKrullDim_zero_of_discreteTopology B.obj.left
  rw [B.dim_eq] at hd
  exact not_lt_of_ge hd (Nat.cast_pos.mpr h)

end Q473.Division
