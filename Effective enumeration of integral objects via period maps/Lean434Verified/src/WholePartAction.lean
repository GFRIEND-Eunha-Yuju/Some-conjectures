import WholeComplexNormal
import WholeCoverAction

/-! # The RET cover of a saturated part as an action of the original atlas

A target on the selected part determines a unique restricted arrow above a
`D`-arrow. Use that arrow to run the given RET transport backwards. The
projection to the normalization is the composite with the clopen inclusion;
its image is precisely the selected part.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open Positive.Active Positive.PathGeneration

namespace Positive.Whole.NormalModification
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 650000
attribute [local instance] NormalModification.qc

variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ}
  {b : Sp ℂ ⟶ S} {A : AtlasAction D a π} (M : NormalModification A)
  [IsAffine Z] [GroupoidLaws D] (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π]
  (C : Positive.Active.Part (M.complex e))

local notation "p" => M.O.ι.fromNormalization
local notation "n" => (p ≫ a)
local notation "F" => pullback.fst D.t n
local notation "ρ" => (C.map ≫ F)

/-- Multiplication projects through both the restriction and the action groupoid. -/
theorem part_join_map {P : Scheme.{0}} (r s : P ⟶ C.atlas.R)
    (h : r ≫ C.atlas.t = s ≫ C.atlas.s) :
    C.atlas.join r s h ≫ ρ = D.join (r ≫ ρ) (s ≫ ρ)
      (LiftedGroupoid.composable (R := C.atlas) (D := D) (M.part_cartesian e C).2
        (M.part_cartesian e C).1.w.symm h) := by
  rw [← Category.assoc, RestrictedAtlas.join_map (M.complex e) C.e C.sat,
    LiftedGroupoid.join_map (R := M.complexGroupoid e) (D := D) (M.cartesian e).2
      (M.cartesian e).1.w.symm (pullback.lift_fst ..)]
  exact Datum.join_congr (Category.assoc _ _ _) (Category.assoc _ _ _)

variable {E G : Type} [TopologicalSpace E] [Group G]
  {f : E → C.complex.obj.ratPt} {d : G → E → E} {l : C.complex.arr.ratPt → E → E}
  {z : E} {H : Subgroup G} {c : Q478.Cover.FiniteImage H}
  (W : C.complex.ActionModel f d l z c)

local notation "q" => W.cover.hom
local notation "Q" => (q ≫ C.e.hom)
local notation "t" => pullback.snd D.t (Q ≫ n)
local notation "k" => actionPullbackMap D.t n Q rfl

/-- The canonical arrow of the restricted atlas over the universal `D`-arrow. -/
def partArrow : pullback D.t (Q ≫ n) ⟶ C.atlas.R :=
  (RestrictedAtlas.target (M.complex e) C.e C.sat).lift k (t ≫ q) (by
    change k ≫ pullback.snd D.t n = (t ≫ q) ≫ C.e.hom
    rw [actionPullbackMap_snd, Category.assoc t q C.e.hom])

local notation "K" => M.partArrow e C W

theorem partArrow_map : K ≫ C.map = k := IsPullback.lift_fst ..

theorem partArrow_target : K ≫ C.atlas.t = t ≫ q := IsPullback.lift_snd ..

theorem partArrow_fst : K ≫ ρ = pullback.fst D.t (Q ≫ n) := by
  rw [← Category.assoc K C.map F, M.partArrow_map, actionPullbackMap_fst]

/-- The two ways to form the arrow scheme of the cover agree by pullback
pasting. No identification of the two groupoids is assumed. -/
theorem partArrow_cartesian : IsPullback K t C.atlas.t q := by
  refine IsPullback.of_right ?_ (M.partArrow_target e C W) (M.part_cartesian e C).2
  rw [M.partArrow_fst, ← Category.assoc q C.e.hom n]
  exact IsPullback.of_hasPullback D.t (Q ≫ n)

/-- Backward action on the actual RET cover. -/
def partOperator : pullback D.t (Q ≫ n) ⟶ W.V.X :=
  C.complex.run W.laws (K ≫ C.atlas.inv) t (by
    rw [Category.assoc K C.atlas.inv, C.atlas.inv_s, M.partArrow_target])

local notation "T" => M.partOperator e C W

theorem partOperator_source : T ≫ q = K ≫ C.atlas.s := by
  rw [partOperator, C.complex.run_target, Category.assoc K C.atlas.inv, C.atlas.inv_t]

theorem partOperator_proj : T ≫ Q = k ≫ M.action.act := by
  have hs : C.atlas.s ≫ C.e.hom = C.map ≫ M.action.act :=
    RestrictedAtlas.source (M.complex e) C.e C.sat
  rw [← Category.assoc T q C.e.hom, M.partOperator_source, Category.assoc K C.atlas.s, hs,
    ← Category.assoc K C.map, M.partArrow_map]

/-- Test the backward action against forward transport on the restricted groupoid. -/
theorem partOperator_iff {P : Scheme.{0}} (u : P ⟶ pullback D.t (Q ≫ n)) (y : P ⟶ W.V.X) :
    u ≫ T = y ↔ ∃ hy : y ≫ q = (u ≫ K) ≫ C.atlas.s,
      C.complex.run W.laws (u ≫ K) y hy = u ≫ t := by
  have := (M.part_geometry e C).1
  have ht : (u ≫ t) ≫ q = (u ≫ K) ≫ C.atlas.t := by
    rw [Category.assoc u t, Category.assoc u K, M.partArrow_target]
  simp only [partOperator, C.complex.pre_run, ← Category.assoc u K C.atlas.inv]
  constructor
  · rintro rfl
    exact ⟨by rw [C.complex.run_target, Category.assoc (u ≫ K) C.atlas.inv, C.atlas.inv_t],
      C.complex.run_inverse' W.laws _ _ ht⟩
  · rintro ⟨hy, he⟩
    have hi := C.complex.run_inverse W.laws (u ≫ K) y hy
    simpa only [he] using hi

theorem partOperator_unit : NormAction.unit D (Q ≫ n) ≫ T = 𝟙 W.V.X := by
  have ht : NormAction.unit D (Q ≫ n) ≫ t = 𝟙 W.V.X := pullback.lift_snd ..
  have hk : NormAction.unit D (Q ≫ n) ≫ K = q ≫ C.atlas.unit := by
    apply (M.part_cartesian e C).2.hom_ext
    · rw [Category.assoc _ K, M.partArrow_fst, Category.assoc q C.atlas.unit,
        ← Category.assoc C.atlas.unit C.map, RestrictedAtlas.unit_map (M.complex e) C.e C.sat,
        Category.assoc C.e.hom (M.complexGroupoid e).unit,
        show (M.complexGroupoid e).unit ≫ F = n ≫ D.unit from pullback.lift_fst ..,
        show NormAction.unit D (Q ≫ n) ≫ pullback.fst D.t (Q ≫ n) = (Q ≫ n) ≫ D.unit from
          pullback.lift_fst ..]
      simp only [Category.assoc]
    · rw [Category.assoc _ K, M.partArrow_target, ← Category.assoc _ t q, ht,
        Category.id_comp, Category.assoc q C.atlas.unit, C.atlas.unit_t, Category.comp_id]
  rw [M.partOperator_iff, hk, ht, ← Category.id_comp (q ≫ C.atlas.unit)]
  exact ⟨by simp, C.complex.run_unit W.laws (𝟙 _)⟩

/-- The restricted join is the lift of the original product. Its transport
is the given forward cocycle, in the order used by `run_comp`. -/
theorem partOperator_comp :
    NormAction.multiply D (Q ≫ n) T (M.action.coverSource Q T (M.partOperator_proj e C W)) ≫ T =
      pullback.fst t T ≫ T := by
  let u := pullback.fst t T
  let v := pullback.snd t T
  let m := NormAction.multiply D (Q ≫ n) T (M.action.coverSource Q T (M.partOperator_proj e C W))
  have uv : u ≫ t = v ≫ T := pullback.condition
  have mt : m ≫ t = v ≫ t := pullback.lift_snd ..
  have ep : (u ≫ K) ≫ C.atlas.t = (v ≫ K) ≫ C.atlas.s := by
    rw [Category.assoc u K, M.partArrow_target, ← Category.assoc u t, uv,
      Category.assoc v T, M.partOperator_source, Category.assoc v K]
  have em : m ≫ K = C.atlas.join (u ≫ K) (v ≫ K) ep := by
    apply (M.part_cartesian e C).2.hom_ext
    · rw [Category.assoc m K, M.partArrow_fst, M.part_join_map]
      unfold m NormAction.multiply
      rw [pullback.lift_fst]
      apply Datum.join_congr
      · rw [Category.assoc u K, M.partArrow_fst]
      · rw [Category.assoc v K, M.partArrow_fst]
    · rw [C.atlas.join_t, Category.assoc m K, Category.assoc v K, M.partArrow_target,
        ← Category.assoc m t, mt, Category.assoc v t]
  obtain ⟨eu, hu⟩ := (M.partOperator_iff e C W u (u ≫ T)).mp rfl
  obtain ⟨ev, hv⟩ := (M.partOperator_iff e C W v (v ≫ T)).mp rfl
  change m ≫ T = u ≫ T
  rw [M.partOperator_iff, em, mt]
  refine ⟨eu.trans (C.atlas.join_s _ _ ep).symm, ?_⟩
  rw [← C.complex.run_comp W.laws _ _ _ eu ep]
  simp only [hu, uv, hv]

/-- The model on the chosen part gives an action over the original `D`. -/
def partAction : AtlasAction D (Q ≫ n) (Q ≫ p ≫ π) :=
  M.action.cover Q T (M.partOperator_proj e C W) (M.partOperator_unit e C W)
    (M.partOperator_comp e C W)

theorem partAction_equivariant : (M.partAction e C W).Equivariant M.action Q :=
  M.action.cover_equivariant Q T (M.partOperator_proj e C W) (M.partOperator_unit e C W)
    (M.partOperator_comp e C W)

/-- Both endpoint squares from the new action groupoid to the restricted
atlas are Cartesian, with the same comparison on arrows. -/
theorem partAction_cartesian :
    IsPullback K (M.partAction e C W).act C.atlas.s q ∧ IsPullback K t C.atlas.t q := by
  refine ⟨IsPullback.of_right ?_ (M.partOperator_source e C W).symm (M.part_cartesian e C).1,
    M.partArrow_cartesian e C W⟩
  rw [M.partArrow_fst, ← Category.assoc q C.e.hom n]
  exact (M.partAction e C W).source_cartesian

/-- For a specified restricted arrow and target sheet the backwards graph
is exactly the transpose of the RET graph, on all scheme-valued tests. -/
theorem partAction_carries_iff {P : Scheme.{0}} (r : P ⟶ C.atlas.R) (x y : P ⟶ W.V.X)
    (hx : x ≫ q = r ≫ C.atlas.t) :
    Carries (M.partAction e C W).act (r ≫ ρ) x y ↔
      ∃ hy : y ≫ q = r ≫ C.atlas.s, C.complex.run W.laws r y hy = x := by
  let i := (M.partArrow_cartesian e C W).lift r x hx.symm
  have ir : i ≫ K = r := IsPullback.lift_fst ..
  have ix : i ≫ t = x := IsPullback.lift_snd ..
  have ip : i ≫ pullback.fst D.t (Q ≫ n) = r ≫ ρ := by
    rw [← M.partArrow_fst e C W, ← Category.assoc i K, ir]
  have h := (M.partAction e C W).on_arrows i
  rw [ip, ix] at h
  have ht := M.partOperator_iff e C W i y
  rw [ir, ix] at ht
  refine ⟨fun h' ↦ ht.mp ((M.partAction e C W).unique h h'), fun h' ↦ ?_⟩
  rw [← ht.mpr h']
  exact h

theorem partAction_run {P : Scheme.{0}} (r : P ⟶ C.atlas.R) (y : P ⟶ W.V.X)
    (hy : y ≫ q = r ≫ C.atlas.s) :
    Carries (M.partAction e C W).act (r ≫ ρ) (C.complex.run W.laws r y hy) y :=
  (M.partAction_carries_iff e C W r _ y (C.complex.run_target W.laws r y hy)).mpr ⟨hy, rfl⟩

/-- Even without specifying a lift to the part, every action arrow and only
such an arrow comes from actual RET transport over its image in `D`. -/
theorem partAction_graph {P : Scheme.{0}} (r : P ⟶ D.R) (x y : P ⟶ W.V.X) :
    Carries (M.partAction e C W).act r x y ↔
      ∃ u : P ⟶ C.atlas.R, u ≫ ρ = r ∧
        ∃ hy : y ≫ q = u ≫ C.atlas.s, C.complex.run W.laws u y hy = x := by
  constructor
  · rintro ⟨hr, h⟩
    let i := pullback.lift r x hr
    refine ⟨i ≫ K, ?_, ?_⟩
    · rw [Category.assoc i K, M.partArrow_fst, pullback.lift_fst]
    · have hi := (M.partOperator_iff e C W i y).mp h
      rwa [show i ≫ t = x from pullback.lift_snd ..] at hi
  · rintro ⟨u, rfl, hy, rfl⟩
    exact M.partAction_run e C W u y hy

/-- The equivariant projection has the model's complex structure and is
finite étale with image exactly the selected clopen, not necessarily all of `N`. -/
theorem partProjection_spec :
    Q ≫ p ≫ π = W.V.π ∧ IsFinite Q ∧ Etale Q ∧ Set.range Q = Set.range C.e.hom := by
  refine ⟨(W.cover ≫ C.inc).over, inferInstance, inferInstance, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨q x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := W.cover.hom.surjective x
    exact ⟨v, rfl⟩

/-- The restricted counterpart of `AtlasAction.cover_of_model`, using the
same scheme, cover and forward transport as the chosen RET model. -/
theorem part_cover_of_model :
    ∃ B : AtlasAction D (Q ≫ n) (Q ≫ p ≫ π), B.Equivariant M.action Q ∧
      ∀ {P : Scheme.{0}} (r : P ⟶ C.atlas.R) (y : P ⟶ W.V.X) (hy : y ≫ q = r ≫ C.atlas.s),
        Carries B.act (r ≫ ρ) (C.complex.run W.laws r y hy) y :=
  ⟨M.partAction e C W, M.partAction_equivariant e C W, fun r y hy ↦ M.partAction_run e C W r y hy⟩

#print axioms part_join_map
#print axioms partArrow
#print axioms partArrow_map
#print axioms partArrow_target
#print axioms partArrow_fst
#print axioms partArrow_cartesian
#print axioms partOperator
#print axioms partOperator_source
#print axioms partOperator_proj
#print axioms partOperator_iff
#print axioms partOperator_unit
#print axioms partOperator_comp
#print axioms partAction
#print axioms partAction_equivariant
#print axioms partAction_cartesian
#print axioms partAction_carries_iff
#print axioms partAction_run
#print axioms partAction_graph
#print axioms partProjection_spec
#print axioms part_cover_of_model

end
end Positive.Whole.NormalModification
