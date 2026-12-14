import Q473.Division.IsogenyClosedPoints
import Q473.Division.SmoothLaw
import Q473.Division.GeometricConnection
import Q473.DepthBridge.BinaryScheme

/-! Closed connected subgroups over algebraically closed fields of characteristic zero. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

namespace ClosedField

variable {k : Type} [Field k] {B : AbelianVariety k} {Y : Over (Spec (.of k))}
    (j : Y ⟶ B.obj)

def ambient {T : Over (Spec (.of k))} (x : T ⟶ Y) : B.sections T :=
  x ≫ j

theorem ambient_natural {R T : Over (Spec (.of k))} (v : R ⟶ T) (x : T ⟶ Y) :
    ambient j (v ≫ x) = B.restrict v (ambient j x) :=
  Category.assoc v x j

theorem ambient_injective [IsClosedImmersion j.left] (T : Over (Spec (.of k))) :
    Function.Injective (ambient j (T := T)) := by
  intro x y h
  ext1
  apply (cancel_mono j.left).mp
  exact congrArg (fun z : T ⟶ B.obj => z.left) h

variable (S : AddSubgroup (B.sections (CMBasePoint k)))
    (hs : ∀ x : B.sections (CMBasePoint k),
      (show CMBasePoint k ⟶ B.obj from x).left (IsLocalRing.closedPoint k) ∈
        Set.range j.left ↔ x ∈ S)

include hs in
theorem ambient_mem {T : Over (Spec (.of k))} (x : T ⟶ Y) (t : CMBasePoint k ⟶ T) :
    B.restrict t (ambient j x) ∈ S := by
  apply (hs _).mp
  exact ⟨x.left (t.left (IsLocalRing.closedPoint k)), rfl⟩

variable [IsAlgClosed k] [IsClosedImmersion j.left]

include hs in
/-- On reduced test schemes of finite type, the subgroup condition at
closed points suffices for scheme-theoretic factorisation. -/
theorem ambient_lift {T : Over (Spec (.of k))} [LocallyOfFiniteType T.hom]
    [AlgebraicGeometry.IsReduced T.left] (u : B.sections T)
    (h : ∀ t : CMBasePoint k ⟶ T, B.restrict t u ∈ S) :
    ∃ x : T ⟶ Y, ambient j x = u := by
  let v : T ⟶ B.obj := u
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  have hr : Set.range v.left ⊆ Set.range j.left := by
    rintro _ ⟨a, rfl⟩
    by_contra ha
    have hne : (v.left ⁻¹' (Set.range j.left)ᶜ).Nonempty := ⟨a, ha⟩
    obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints hne
      (j.left.isClosedMap.isClosed_range.isOpen_compl.preimage v.left.continuous).isLocallyClosed
    let p := pointOfClosedPoint T.hom z hc
    let t : CMBasePoint k ⟶ T := Over.homMk p (pointOfClosedPoint_comp T.hom z hc)
    have ht : v.left (p (IsLocalRing.closedPoint k)) ∈ Set.range j.left :=
      (hs _).mpr (h t)
    rw [show p (IsLocalRing.closedPoint k) = z from pointOfClosedPoint_apply T.hom z hc _] at ht
    exact hz ht
  obtain ⟨w, hw⟩ := Q473.CountBridge.lift_through_closed j.left v.left hr
  have hb : w ≫ Y.hom = T.hom := by rw [← j.w, ← Category.assoc, hw, v.w]
  refine ⟨Over.homMk w hb, ?_⟩
  change (Over.homMk w hb ≫ j) = v
  ext1
  exact hw

include hs in
theorem ambient_zero (T : Over (Spec (.of k))) : ∃ x : T ⟶ Y, ambient j x = 0 := by
  let v : T ⟶ CMBasePoint k := Over.homMk T.hom (Category.comp_id _)
  let : LocallyOfFiniteType (CMBasePoint k).hom := by
    change LocallyOfFiniteType (𝟙 (Spec (.of k)))
    infer_instance
  let : AlgebraicGeometry.IsReduced (CMBasePoint k).left := by
    change AlgebraicGeometry.IsReduced (Spec (.of k))
    infer_instance
  obtain ⟨z, hz⟩ := ambient_lift j S hs (0 : B.sections (CMBasePoint k))
    (fun t => by rw [map_zero]; exact S.zero_mem)
  exact ⟨v ≫ z, by rw [ambient_natural, hz, map_zero]⟩

variable [IsProper Y.hom] [AlgebraicGeometry.IsReduced (pullback Y.hom Y.hom)]

include hs in
/-- Lift subtraction on the reduced square, then pull it back to an arbitrary test scheme. -/
theorem ambient_sub {T : Over (Spec (.of k))} (x y : T ⟶ Y) :
    ∃ z : T ⟶ Y, ambient j z = ambient j x - ambient j y := by
  let P := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
  let p : P ⟶ Y := Over.homMk (pullback.fst _ _) rfl
  let q : P ⟶ Y := Over.homMk (pullback.snd _ _) pullback.condition.symm
  let : LocallyOfFiniteType P.hom := by
    change LocallyOfFiniteType (pullback.fst Y.hom Y.hom ≫ Y.hom)
    infer_instance
  let : AlgebraicGeometry.IsReduced P.left := by
    change AlgebraicGeometry.IsReduced (pullback Y.hom Y.hom)
    infer_instance
  obtain ⟨z, hz⟩ := ambient_lift j S hs (ambient j p - ambient j q)
    (fun t => by
      rw [map_sub]
      exact S.sub_mem (ambient_mem j S hs p t) (ambient_mem j S hs q t))
  let v : T ⟶ P := Over.homMk (pullback.lift x.left y.left (x.w.trans y.w.symm))
    (by change _ ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = _; rw [pullback.lift_fst_assoc, x.w])
  have hp : v ≫ p = x := by ext1; exact pullback.lift_fst _ _ _
  have hq : v ≫ q = y := by ext1; exact pullback.lift_snd _ _ _
  exact ⟨v ≫ z, by
    rw [ambient_natural, hz, map_sub, ← ambient_natural, ← ambient_natural, hp, hq]⟩

def sectionSubgroup (T : Over (Spec (.of k))) : AddSubgroup (B.sections T) where
  carrier := Set.range (ambient j (T := T))
  zero_mem' := ambient_zero j S hs T
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := ambient_zero j S hs T
    obtain ⟨w,hw⟩ := ambient_sub j S hs z x
    exact ⟨w, by rw [hw, hz, zero_sub]⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := ambient_zero j S hs T
    obtain ⟨w,hw⟩ := ambient_sub j S hs z y
    obtain ⟨u,hu⟩ := ambient_sub j S hs x w
    exact ⟨u, by rw [hu, hw, hz, zero_sub, sub_neg_eq_add]⟩

def sectionEquiv (T : Over (Spec (.of k))) :
    (T ⟶ Y) ≃ ↥(sectionSubgroup j S hs T) :=
  Equiv.ofInjective (ambient j) (ambient_injective j T)

theorem section_add (T : Over (Spec (.of k))) (x y : T ⟶ Y) :
    let := (sectionEquiv j S hs T).addCommGroup
    ambient j (x + y) = ambient j x + ambient j y := by
  let := (sectionEquiv j S hs T).addCommGroup
  exact congrArg Subtype.val ((sectionEquiv j S hs T).addEquiv.map_add x y)

def law : CommutativeLaw Y where
  groupLaw T := (sectionEquiv j S hs T).addCommGroup
  natural := by
    intro R T v x y
    let := (sectionEquiv j S hs T).addCommGroup
    let := (sectionEquiv j S hs R).addCommGroup
    apply ambient_injective j R
    rw [ambient_natural, section_add j S hs, map_add, section_add j S hs,
      ambient_natural, ambient_natural]

end ClosedField

open ClosedField

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (B : AbelianVariety k)

/-- A connected closed locus whose rational points form a subgroup carries
an abelian variety structure with the prescribed support and rational image. -/
theorem closedFieldSubgroup (S : AddSubgroup (B.sections (CMBasePoint k)))
    (Z : Set B.obj.left) (hz : IsClosed Z) (hc : _root_.IsConnected Z)
    (hs : ∀ x : B.sections (CMBasePoint k),
      (show CMBasePoint k ⟶ B.obj from x).left (IsLocalRing.closedPoint k) ∈ Z ↔ x ∈ S) :
    ∃ (D : AbelianVariety k) (j : GroundMap D B), IsClosedImmersion (isogenyMap j).left ∧
      Set.range (isogenyMap j).left = Z ∧ (j.app (CMBasePoint k)).range = S := by
  let : IsProper B.obj.hom := B.proper
  obtain ⟨X,i,hi,hr,hred⟩ := reduced_closed Z hz
  let Y := Over.mk (i ≫ B.obj.hom)
  let v : Y ⟶ B.obj := Over.homMk i rfl
  let : IsClosedImmersion v.left := hi
  have hs' : ∀ x : B.sections (CMBasePoint k),
      (show CMBasePoint k ⟶ B.obj from x).left (IsLocalRing.closedPoint k) ∈ Set.range v.left
        ↔ x ∈ S := by
    rw [show Set.range v.left = Z from hr]
    exact hs
  have hp : IsProper Y.hom := by
    change IsProper (i ≫ B.obj.hom)
    infer_instance
  have hX : ConnectedSpace X := by
    apply i.isClosedEmbedding.toIsEmbedding.toHomeomorph.connectedSpace_iff.mpr
    apply isConnected_iff_connectedSpace.mp
    rw [hr]
    exact hc
  let : ConnectedSpace Y.left := hX
  let : AlgebraicGeometry.IsReduced Y.left := hred
  let : AlgebraicGeometry.IsReduced (pullback Y.hom Y.hom) := reduced_square Y.hom
  let G := law v S hs'
  obtain ⟨z, _⟩ := ambient_zero v S hs' (CMBasePoint k)
  have hgc : GeometricallyConnected Y.hom :=
    geometrically_connected_of_section Y.hom z.left z.w
  obtain ⟨d, hd⟩ := Q473.CountBridge.exists_scheme_dimension_bound Y.hom
  obtain ⟨n, hn⟩ := scheme_dim_nat_of_bound (Classical.choice (inferInstance : Nonempty X)) hd
  let D : AbelianVariety k := {
    obj := Y
    smooth := G.smooth
    proper := hp
    connected := hgc
    dim := n
    dim_eq := hn
    groupLaw := G.groupLaw
    natural := G.natural }
  let j : GroundMap D B := {
    app := fun T => AddMonoidHom.mk' (fun x => ambient v (show T ⟶ Y from x))
      (section_add v S hs' T)
    natural := fun t x => ambient_natural v t x }
  have he : isogenyMap j = v := Category.id_comp v
  refine ⟨D,j, by rw [he]; exact hi, by rw [he]; exact hr, ?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    apply (hs' _).mp
    exact ⟨(show CMBasePoint k ⟶ Y from y).left (IsLocalRing.closedPoint k), rfl⟩
  · intro hx
    let : LocallyOfFiniteType (CMBasePoint k).hom := by
      change LocallyOfFiniteType (𝟙 (Spec (.of k)))
      infer_instance
    let : AlgebraicGeometry.IsReduced (CMBasePoint k).left := by
      change AlgebraicGeometry.IsReduced (Spec (.of k))
      infer_instance
    obtain ⟨y, hy⟩ := ambient_lift v S hs' x (fun t => by
      have ht : t = 𝟙 (CMBasePoint k) := by
        ext1
        exact (Category.comp_id t.left).symm.trans t.w
      rw [ht, B.restrict_id]
      exact hx)
    exact ⟨y, hy⟩

end Q473.Division
