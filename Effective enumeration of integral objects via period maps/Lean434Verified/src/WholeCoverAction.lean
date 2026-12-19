import WholeActionGroupoid
import PositiveActionPullback
import PathAction

/-! # Lifting an atlas action to a cover

The compatibility square is over the original action, not just its two
coordinates. In particular the projection need not distinguish the sheets.
For a RET cover of the action groupoid we use the actual transport on the
cover, in the reverse direction, and its cocycle on scheme-valued tests. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Positive.Active
open Positive.PathGeneration

namespace Positive.Whole.AtlasAction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {S B X : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
  (A : AtlasAction D a π)

section Diagrams
variable {V : Scheme.{0}} (q : V ⟶ X) (h : pullback D.t (q ≫ a) ⟶ V)
  (hq : h ≫ q = actionPullbackMap D.t a q rfl ≫ A.act)

include hq in
theorem coverSource : h ≫ q ≫ a = pullback.fst D.t (q ≫ a) ≫ D.s := by
  rw [← Category.assoc, hq, Category.assoc, A.source, actionPullbackMap_fst_assoc]

variable (hu : NormAction.unit D (q ≫ a) ≫ h = 𝟙 V)
  (hm : NormAction.multiply D (q ≫ a) h (A.coverSource q h hq) ≫ h =
    pullback.fst (pullback.snd D.t (q ≫ a)) h ≫ h)

/-- A single identity and a single multiplication diagram on the universal
arrows imply the action laws on every test scheme. -/
def cover : AtlasAction D (q ≫ a) (q ≫ π) where
  act := h
  source := A.coverSource q h hq
  «over» := by
    rw [← Category.assoc, hq, Category.assoc, A.over, actionPullbackMap_snd_assoc]
  unit := by
    intro P x
    have e : (x ≫ (q ≫ a) ≫ D.unit) ≫ D.t = x ≫ q ≫ a := by simp
    refine ⟨e, ?_⟩
    have eu : pullback.lift (x ≫ (q ≫ a) ≫ D.unit) x e = x ≫ NormAction.unit D (q ≫ a) := by
      apply pullback.hom_ext <;> rw [Category.assoc x (NormAction.unit D (q ≫ a))] <;>
        simp only [NormAction.unit, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
    rw [eu, Category.assoc, hu, Category.comp_id]
  cocycle := by
    rintro P r s x y z e ⟨es, hy⟩ ⟨er, hz⟩
    let u := pullback.lift r y er
    let v := pullback.lift s x es
    have huv : u ≫ pullback.snd D.t (q ≫ a) = v ≫ h :=
      (pullback.lift_snd r y er).trans hy.symm
    let p := pullback.lift u v huv
    have ej := (D.join_t r s e).trans es
    refine ⟨ej, ?_⟩
    have em : pullback.lift (D.join r s e) x ej =
        p ≫ NormAction.multiply D (q ≫ a) h (A.coverSource q h hq) := by
      apply pullback.hom_ext
      · simp only [p, u, v, NormAction.multiply, Category.assoc, pullback.lift_fst,
          D.pre_join, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      · simp only [p, v, NormAction.multiply, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
    rw [em, Category.assoc, hm]
    exact (pullback.lift_fst_assoc u v huv h).trans hz

/-- Equivariance on arbitrary schemes follows from the one square over `A.act`. -/
theorem cover_equivariant : (A.cover q h hq hu hm).Equivariant A q := by
  rintro P r x y ⟨e, rfl⟩
  have k := A.on_arrows (pullback.lift r x e ≫ actionPullbackMap D.t a q rfl)
  rw [Category.assoc, actionPullbackMap_fst, pullback.lift_fst, Category.assoc,
    actionPullbackMap_snd, pullback.lift_snd_assoc, Category.assoc, ← hq, ← Category.assoc] at k
  exact k

end Diagrams

section Transport
variable [GroupoidLaws D] [IsSeparated π] (b : B ⟶ S) (e : a ≫ D.p = π ≫ b)
  (J : ComplexAtlas (A.groupoid b e)) {V : SchFT ℂ} {q : V ⟶ J.obj}
  [Etale q.hom] [IsSeparated q.hom] {act : J.arr.ratPt → V.ratPt → V.ratPt}
  (L : J.Laws q.pt act)

local notation "𝒢" => A.groupoid b e
local notation "k" => actionPullbackMap D.t a q.hom rfl
local notation "t" => pullback.snd D.t (q.hom ≫ a)

/-- The RET arrow goes from source to target. Lift the prescribed target
along `q`, and transport it along the inverse arrow of the action groupoid. -/
def retOperator : pullback D.t (q.hom ≫ a) ⟶ V.X :=
  J.run L (k ≫ (𝒢).inv) t (by rw [Category.assoc, (𝒢).inv_s]; exact (actionPullbackMap_snd D.t a q.hom rfl).symm)

theorem retOperator_proj : A.retOperator b e J L ≫ q.hom = k ≫ A.act := by
  rw [retOperator, J.run_target, Category.assoc, (𝒢).inv_t]
  rfl

/-- Characterization by the *forward* RET arrow. In particular we can use
`run_comp` in its original order without postulating an inverse cocycle. -/
theorem retOperator_iff {P : Scheme.{0}} (p : P ⟶ pullback D.t (q.hom ≫ a)) (w : P ⟶ V.X) :
    p ≫ A.retOperator b e J L = w ↔
      ∃ hw : w ≫ q.hom = (p ≫ k) ≫ (𝒢).s, J.run L (p ≫ k) w hw = p ≫ t := by
  have := A.groupoid_laws b e
  have ht : (p ≫ t) ≫ q.hom = (p ≫ k) ≫ (𝒢).t := by
    rw [Category.assoc, Category.assoc, show k ≫ (𝒢).t = t ≫ q.hom from actionPullbackMap_snd ..]
  simp only [retOperator, J.pre_run, ← Category.assoc p k (𝒢).inv]
  constructor
  · rintro rfl
    exact ⟨by rw [J.run_target, Category.assoc, (𝒢).inv_t], J.run_inverse' L _ _ ht⟩
  · rintro ⟨hw, he⟩
    have hi := J.run_inverse L (p ≫ k) w hw
    simpa only [he] using hi

theorem retOperator_unit : NormAction.unit D (q.hom ≫ a) ≫ A.retOperator b e J L = 𝟙 V.X := by
  have hk : NormAction.unit D (q.hom ≫ a) ≫ k = q.hom ≫ (𝒢).unit := by
    change _ = q.hom ≫ NormAction.unit D a
    apply pullback.hom_ext <;>
      simp only [Category.assoc, actionPullbackMap_fst, actionPullbackMap_snd, NormAction.unit,
        pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp]
    exact (Category.comp_id q.hom).symm
  rw [A.retOperator_iff, hk, show NormAction.unit D (q.hom ≫ a) ≫ t = 𝟙 _ from pullback.lift_snd ..,
    ← Category.id_comp (q.hom ≫ (𝒢).unit)]
  exact ⟨by simp, J.run_unit L (𝟙 _)⟩

local notation "H" => A.retOperator b e J L

theorem retOperator_comp :
    NormAction.multiply D (q.hom ≫ a) H (A.coverSource q.hom H (A.retOperator_proj b e J L)) ≫ H =
      pullback.fst t H ≫ H := by
  let u := pullback.fst t H
  let v := pullback.snd t H
  let m := NormAction.multiply D (q.hom ≫ a) H (A.coverSource q.hom H (A.retOperator_proj b e J L))
  have uv : u ≫ t = v ≫ H := pullback.condition
  have ep : (u ≫ k) ≫ (𝒢).t = (v ≫ k) ≫ (𝒢).s := by
    change (u ≫ k) ≫ pullback.snd D.t a = (v ≫ k) ≫ A.act
    rw [Category.assoc, actionPullbackMap_snd, ← Category.assoc, uv,
      Category.assoc, A.retOperator_proj, Category.assoc]
  have em : m ≫ k = (𝒢).join (u ≫ k) (v ≫ k) ep := by
    apply pullback.hom_ext
    · rw [Category.assoc, actionPullbackMap_fst,
        LiftedGroupoid.join_map (R := 𝒢) (D := D) (IsPullback.of_hasPullback D.t a)
          A.source (pullback.lift_fst ..)]
      simp only [m, u, v, NormAction.multiply, pullback.lift_fst, Category.assoc, actionPullbackMap_fst]
    · change (m ≫ k) ≫ (𝒢).t = _ ≫ (𝒢).t
      rw [(𝒢).join_t, Category.assoc, Category.assoc,
        show k ≫ (𝒢).t = t ≫ q.hom from actionPullbackMap_snd .., ← Category.assoc]
      rw [show m ≫ t = v ≫ t from pullback.lift_snd .., Category.assoc]
  obtain ⟨eu, hu⟩ := (A.retOperator_iff b e J L u (u ≫ H)).mp rfl
  obtain ⟨ev, hv⟩ := (A.retOperator_iff b e J L v (v ≫ H)).mp rfl
  change m ≫ H = u ≫ H
  rw [A.retOperator_iff, em, show m ≫ t = v ≫ t from pullback.lift_snd ..]
  refine ⟨eu.trans ((𝒢).join_s _ _ ep).symm, ?_⟩
  rw [← J.run_comp L _ _ _ eu ep]
  simp only [hu, uv, hv]

/-- The cover with its actual RET action, not just an existence statement
about a map with prescribed coordinates. -/
def retCover : AtlasAction D (q.hom ≫ a) (q.hom ≫ π) :=
  A.cover q.hom H (A.retOperator_proj b e J L) (A.retOperator_unit b e J L)
    (A.retOperator_comp b e J L)

theorem retCover_equivariant : (A.retCover b e J L).Equivariant A q.hom :=
  A.cover_equivariant q.hom H (A.retOperator_proj b e J L) (A.retOperator_unit b e J L)
    (A.retOperator_comp b e J L)

/-- On a lifted arrow, the graph of the backwards action is precisely the
transpose of the graph of forward transport, including over nonreduced tests. -/
theorem retCover_carries_iff {P : Scheme.{0}} (r : P ⟶ (𝒢).R) (x y : P ⟶ V.X)
    (hx : x ≫ q.hom = r ≫ (𝒢).t) :
    Carries (A.retCover b e J L).act (r ≫ pullback.fst D.t a) x y ↔
      ∃ hy : y ≫ q.hom = r ≫ (𝒢).s, J.run L r y hy = x := by
  have ex : (r ≫ pullback.fst D.t a) ≫ D.t = x ≫ q.hom ≫ a := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, hx]
    rfl
  let p := pullback.lift (r ≫ pullback.fst D.t a) x ex
  have pk : p ≫ k = r := by
    apply pullback.hom_ext
    · rw [Category.assoc, actionPullbackMap_fst, pullback.lift_fst]
    · rw [Category.assoc, actionPullbackMap_snd, pullback.lift_snd_assoc, hx]
      rfl
  have ht := A.retOperator_iff b e J L p y
  rw [pk, show p ≫ t = x from pullback.lift_snd ..] at ht
  exact ⟨fun ⟨_, h⟩ => ht.mp h, fun h => ⟨ex, ht.mpr h⟩⟩

end Transport

/-- Direct input from `ComplexAtlas.action_of_ret` or `ret_boundary_action`.
The same finite étale surjection and the same action on its sheets are kept. -/
theorem cover_of_model [GroupoidLaws D] [IsSeparated π] (b : B ⟶ S) (e : a ≫ D.p = π ≫ b)
    (J : ComplexAtlas (A.groupoid b e)) {E G : Type} [TopologicalSpace E] [Group G]
    {p : E → J.obj.ratPt} {d : G → E → E} {l : J.arr.ratPt → E → E} {z : E}
    {H : Subgroup G} {c : Q478.Cover.FiniteImage H} (M : J.ActionModel p d l z c) :
    ∃ C : AtlasAction D (M.cover.hom ≫ a) (M.cover.hom ≫ π),
      C.Equivariant A M.cover.hom ∧
      ∀ {P : Scheme.{0}} (r : P ⟶ (A.groupoid b e).R) (y : P ⟶ M.V.X)
        (hy : y ≫ M.cover.hom = r ≫ (A.groupoid b e).s),
        Carries C.act (r ≫ pullback.fst D.t a) (J.run M.laws r y hy) y := by
  refine ⟨A.retCover b e J M.laws, A.retCover_equivariant b e J M.laws, ?_⟩
  intro P r y hy
  exact (A.retCover_carries_iff b e J M.laws r _ y (J.run_target M.laws r y hy)).mpr ⟨hy, rfl⟩

#print axioms cover
#print axioms cover_equivariant
#print axioms retCover
#print axioms retCover_equivariant
#print axioms retCover_carries_iff
#print axioms cover_of_model

end
end Positive.Whole.AtlasAction
