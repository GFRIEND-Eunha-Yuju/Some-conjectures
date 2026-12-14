import Q473.Division.GroupTranslation
import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.Noetherian

/-! The identity component of a kernel with infinitely many rational points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge TopologicalSpace
namespace Q473.Division

private theorem component_collision {X I : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (K : Set X) (p : I → K) (hi : Infinite I) :
    ∃ i j : I, i ≠ j ∧ (p j).val ∈ connectedComponentIn K (p i).val := by
  have : NoetherianSpace K := NoetherianSpace.set K
  have : Finite (irreducibleComponents K) := NoetherianSpace.finite_irreducibleComponents
  let c : I → irreducibleComponents K := fun i =>
    ⟨irreducibleComponent (p i), irreducibleComponent_mem_irreducibleComponents (p i)⟩
  by_contra h
  apply not_finite_iff_infinite.mpr hi
  apply Finite.of_injective c
  intro i j e
  by_contra he
  have ec : irreducibleComponent (p i) = irreducibleComponent (p j) := congrArg Subtype.val e
  have hc : IsPreconnected (Subtype.val '' irreducibleComponent (p i) : Set X) :=
    isIrreducible_irreducibleComponent.isConnected.isPreconnected.image _
      continuous_subtype_val.continuousOn
  apply h
  refine ⟨i, j, he, hc.subset_connectedComponentIn
    ⟨p i, mem_irreducibleComponent, rfl⟩ ?_ ⟨p j, ?_, rfl⟩⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rw [ec]
    exact mem_irreducibleComponent

private theorem component_subgroup {X G : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [AddCommGroup G] (H : AddSubgroup G) (hi : Infinite H) (K : Set X)
    (hK : IsClosed K) (p : G → X) (hp : ∀ x, p x ∈ K ↔ x ∈ H)
    (t : G → X → X) (ht : ∀ x, Continuous (t x)) (htp : ∀ x y, t x (p y) = p (y + x))
    (htK : ∀ x ∈ H, Set.MapsTo (t x) K K) :
    ∃ S : AddSubgroup G, S ≠ ⊥ ∧ IsClosed (connectedComponentIn K (p 0)) ∧
      _root_.IsConnected (connectedComponentIn K (p 0)) ∧
      ∀ x, p x ∈ connectedComponentIn K (p 0) ↔ x ∈ S := by
  have hz : p 0 ∈ K := (hp 0).mpr H.zero_mem
  have move (x : G) (hx : x ∈ H) (y z : G) (hy : p y ∈ K)
      (h : p z ∈ connectedComponentIn K (p y)) :
      p (z + x) ∈ connectedComponentIn K (p (y + x)) := by
    rw [← htp, ← htp]
    exact connectedComponentIn_mono _ (htK x hx).image_subset
      ((ht x).continuousOn.mapsTo_connectedComponentIn hy h)
  let S : AddSubgroup G := {
    carrier := {x | p x ∈ connectedComponentIn K (p 0)}
    zero_mem' := mem_connectedComponentIn hz
    add_mem' := by
      intro x y hx hy
      have hy' : p y ∈ connectedComponentIn K (p 0) := hy
      have hm := move y ((hp y).mp (connectedComponentIn_subset _ _ hy')) 0 x hz hx
      rw [zero_add, ← connectedComponentIn_eq hy'] at hm
      exact hm
    neg_mem' := by
      intro x hx
      have hx' : p x ∈ connectedComponentIn K (p 0) := hx
      have hpx := connectedComponentIn_subset _ _ hx'
      have hm := move (-x) (H.neg_mem ((hp x).mp hpx)) x 0 hpx
        (by rw [← connectedComponentIn_eq hx']; exact mem_connectedComponentIn hz)
      rw [zero_add, add_neg_cancel] at hm
      exact hm }
  refine ⟨S, ?_, ?_, isConnected_connectedComponentIn_iff.mpr hz, fun _ => Iff.rfl⟩
  · obtain ⟨x, y, hne, he⟩ := component_collision K
      (fun x : H => ⟨p x.val, (hp x.val).mpr x.property⟩) hi
    have hm := move (-x.val) (H.neg_mem x.property) x.val y.val
      ((hp x.val).mpr x.property) he
    rw [add_neg_cancel, ← sub_eq_add_neg] at hm
    have hs : y.val - x.val ∈ S := hm
    intro hbot
    rw [hbot, AddSubgroup.mem_bot] at hs
    exact hne (Subtype.ext (sub_eq_zero.mp hs).symm)
  · apply isClosed_of_closure_subset
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hz))
      (closure_minimal (connectedComponentIn_subset _ _) hK)

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {B C : AbelianVariety k}

private def kernelPoint (A : AbelianVariety k) (x : A.sections (CMBasePoint k)) : A.obj.left :=
  (show CMBasePoint k ⟶ A.obj from x).left (IsLocalRing.closedPoint k)

/-- The connected component at zero in the topological fibre of a nonzero map
contains a nontrivial subgroup of rational points when the point kernel is infinite. -/
theorem infinite_kernel_subgroup (f : GroundMap B C) (hf : f.app (CMBasePoint k) ≠ 0)
    (hi : Infinite (f.app (CMBasePoint k)).ker) :
    ∃ (S : AddSubgroup (B.sections (CMBasePoint k))) (Z : Set B.obj.left),
      S ≠ ⊥ ∧ IsClosed Z ∧ _root_.IsConnected Z ∧ Z ≠ Set.univ ∧
      ∀ x : B.sections (CMBasePoint k),
        (show CMBasePoint k ⟶ B.obj from x).left (IsLocalRing.closedPoint k) ∈ Z ↔ x ∈ S := by
  have : IsProper B.obj.hom := B.proper
  have : IsProper C.obj.hom := C.proper
  have : JacobsonSpace B.obj.left := LocallyOfFiniteType.jacobsonSpace B.obj.hom
  have : AlgebraicGeometry.IsNoetherian B.obj.left := by
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian B.obj.hom,
      QuasiCompact.compactSpace_of_compactSpace B.obj.hom⟩
  let K := (isogenyMap f).left ⁻¹' {kernelPoint C 0}
  have hK : IsClosed K := by
    let o : CMBasePoint k ⟶ C.obj := (0 : C.sections (CMBasePoint k))
    have hc : IsClosed {kernelPoint C 0} :=
      (pointEquivClosedPoint C.obj.hom ⟨o.left, o.w⟩).property
    exact hc.preimage (isogenyMap f).left.continuous
  have hp (x : B.sections (CMBasePoint k)) :
      kernelPoint B x ∈ K ↔ x ∈ (f.app (CMBasePoint k)).ker := by
    have e : kernelPoint C (f.app (CMBasePoint k) x) = (isogenyMap f).left (kernelPoint B x) := by
      rw [isogenyMap_app]
      rfl
    change (isogenyMap f).left (kernelPoint B x) = kernelPoint C 0 ↔ f.app (CMBasePoint k) x = 0
    rw [← e]
    refine ⟨fun h => ?_, congrArg (kernelPoint C)⟩
    let u : CMBasePoint k ⟶ C.obj := f.app (CMBasePoint k) x
    let o : CMBasePoint k ⟶ C.obj := (0 : C.sections (CMBasePoint k))
    change u = o
    ext1
    exact ext_of_apply_closedPoint_eq C.obj.hom u.w o.w h
  let t (x : B.sections (CMBasePoint k)) := (groupTranslation B x).hom.left
  have htp (x y : B.sections (CMBasePoint k)) :
      t x (kernelPoint B y) = kernelPoint B (y + x) := by
    exact congrArg (fun u : CMBasePoint k ⟶ B.obj => u.left (IsLocalRing.closedPoint k))
      (groupTranslation_apply B x y)
  have htK (x : B.sections (CMBasePoint k)) (hx : x ∈ (f.app (CMBasePoint k)).ker) :
      Set.MapsTo (t x) K K := by
    intro z hz
    by_contra hn
    have hne : (K ∩ (t x ⁻¹' K)ᶜ).Nonempty := ⟨z, hz, hn⟩
    obtain ⟨w, ⟨hw, hw'⟩, hc⟩ := nonempty_inter_closedPoints hne
      (hK.isLocallyClosed.inter (hK.preimage (t x).continuous).isOpen_compl.isLocallyClosed)
    let y : B.sections (CMBasePoint k) := Over.homMk (pointOfClosedPoint B.obj.hom w hc)
      (pointOfClosedPoint_comp B.obj.hom w hc)
    have ey : kernelPoint B y = w :=
      pointOfClosedPoint_apply B.obj.hom w hc (IsLocalRing.closedPoint k)
    apply hw'
    change t x w ∈ K
    rw [← ey, htp, hp]
    exact (f.app (CMBasePoint k)).ker.add_mem ((hp y).mp (ey.symm ▸ hw)) hx
  obtain ⟨S, hs, hc, hconn, hmem⟩ := component_subgroup (f.app (CMBasePoint k)).ker hi K hK
    (kernelPoint B) hp (fun x => t x) (fun x => (t x).continuous) htp htK
  refine ⟨S, connectedComponentIn K (kernelPoint B 0), hs, hc, hconn, ?_, hmem⟩
  intro he
  apply hf
  apply AddMonoidHom.ext
  intro x
  exact (hp x).mp (connectedComponentIn_subset K (kernelPoint B 0)
    (by rw [he]; exact Set.mem_univ _))

end Q473.Division
