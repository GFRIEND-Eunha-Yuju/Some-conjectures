import Q473.Division.GroupTranslation
import Q473.CountBridge.Dimension

/-! A proper closed subgroup of a simple abelian variety has trivial
inclusion on geometric points. -/

open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge TopologicalSpace
namespace Q473.Division

/-- A nonempty irreducible open set can be moved to a neighbourhood of
each closed point. Thus every open set has open closure. -/
private theorem irreducible_of_closed_transitive {X : Type} [TopologicalSpace X]
    [NoetherianSpace X] [JacobsonSpace X] [ConnectedSpace X]
    (tr : ∀ x y : X, IsClosed {x} → IsClosed {y} → ∃ e : X ≃ₜ X, e x = y) :
    IrreducibleSpace X := by
  let z := Classical.arbitrary X
  obtain ⟨V, hV, hv, hcomp⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    _ (irreducibleComponent_mem_irreducibleComponents z)
  have hir : IsPreirreducible V :=
    isIrreducible_irreducibleComponent.isPreirreducible.open_subset hV hcomp
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hv hV.isLocallyClosed
  have : PreirreducibleSpace X := by
    apply (preirreducibleSpace_iff_open_dense X).mpr
    intro U hU hu
    have ho : IsOpen (closure U) := by
      apply subset_interior_iff_isOpen.mp
      by_contra h
      obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Set.inter_compl_nonempty_iff.mpr h)
        (isClosed_closure.inter isOpen_interior.isClosed_compl).isLocallyClosed
      obtain ⟨e, he⟩ := tr x y hxc hyc
      have hw := e.isOpenMap _ hV
      have hyw : y ∈ e '' V := ⟨x, hx, he⟩
      have hi : (e '' V ∩ U).Nonempty := mem_closure_iff.mp hy.1 _ hw hyw
      have hsub : e '' V ⊆ closure U :=
        (subset_closure_inter_of_isPreirreducible_of_isOpen
          (hir.image e e.continuous.continuousOn) hU hi).trans (closure_mono Set.inter_subset_right)
      exact hy.2 (interior_maximal hsub hw hyw)
    exact dense_iff_closure_eq.mpr
      (IsClopen.eq_univ ⟨isClosed_closure, ho⟩ (hu.mono subset_closure))
  exact ⟨inferInstance⟩

variable {k : Type} [Field k] [IsAlgClosed k] {B C : AbelianVariety k}

/-- Translations act transitively on closed points over an algebraically closed field. -/
theorem abelian_irreducible (A : AbelianVariety k) : IrreducibleSpace A.obj.left := by
  have : IsProper A.obj.hom := A.proper
  have : GeometricallyConnected A.obj.hom := A.connected
  have : ConnectedSpace A.obj.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton A.obj.hom
  have : AlgebraicGeometry.IsNoetherian A.obj.left := by
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian A.obj.hom,
      QuasiCompact.compactSpace_of_compactSpace A.obj.hom⟩
  have : JacobsonSpace A.obj.left := LocallyOfFiniteType.jacobsonSpace A.obj.hom
  apply irreducible_of_closed_transitive
  intro x y hx hy
  let a : A.sections (CMBasePoint k) :=
    Over.homMk (pointOfClosedPoint A.obj.hom x hx) (pointOfClosedPoint_comp A.obj.hom x hx)
  let b : A.sections (CMBasePoint k) :=
    Over.homMk (pointOfClosedPoint A.obj.hom y hy) (pointOfClosedPoint_comp A.obj.hom y hy)
  let t := groupTranslation A (b - a)
  have ht : (show CMBasePoint k ⟶ A.obj from a) ≫ t.hom =
      (show CMBasePoint k ⟶ A.obj from b) := by
    refine (groupTranslation_apply A (b - a) a).trans ?_
    change a + (b - a) = b
    rw [add_comm a (b - a), sub_add_cancel]
  have he := congrArg (fun p : CMBasePoint k ⟶ A.obj =>
    p.left (IsLocalRing.closedPoint k)) ht
  change t.hom.left (pointOfClosedPoint A.obj.hom x hx (IsLocalRing.closedPoint k)) =
    pointOfClosedPoint A.obj.hom y hy (IsLocalRing.closedPoint k) at he
  have ex := pointOfClosedPoint_apply A.obj.hom x hx (IsLocalRing.closedPoint k)
  have ey := pointOfClosedPoint_apply A.obj.hom y hy (IsLocalRing.closedPoint k)
  exact ⟨t.hom.left.homeomorph, (congrArg t.hom.left ex.symm).trans (he.trans ey)⟩

theorem simple_subgroup_surjective (hC : SimpleOverClosure C) (f : GroundMap B C)
    [IsClosedImmersion (isogenyMap f).left] (hf : f.app (CMBasePoint k) ≠ 0) :
    Surjective (isogenyMap f).left := by
  have := abelian_irreducible C
  rw [AlgebraicGeometry.surjective_iff, ← Set.range_eq_univ]
  by_contra hn
  have hdim := Q473.CountBridge.dim_lt_of_closedEmbedding
    (isogenyMap f).left.isClosedEmbedding hn C.dim_eq
  rw [B.dim_eq, C.dim_eq, Nat.cast_lt] at hdim
  apply hf
  apply hC.2 B hdim
  refine ⟨(isogenyMap f).left, ?_, ?_⟩
  · rw [Category.comp_id]
    exact (isogenyMap f).w
  · intro x
    rw [isogenyMap_app]
    rfl

end Q473.Division
