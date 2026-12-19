import TestOrbit49Compare
import TestStrict49Atlas
import WholeCoverAction
import WholeEquivariantDescent
import WholeOpenAction
import WholeNormalFinite
import WholeNormalOpen
import PositiveNormAction

/-! # §6: transport through an integral modification and a finite étale cover

The lifted operators are constrained by the actual projection to the given
scheme, not by a monic graph of its anchor and base map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
variable {S B X V W P : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
  {c : W ⟶ D.U} {ρ : W ⟶ B}
  (A : AtlasAction D a π) (q : V ⟶ X) (i : W ⟶ V) (C : AtlasAction D c ρ)

section Lift
local notation "b" => q ≫ a
local notation "F" => pullback.fst D.t (q ≫ a)
local notation "T" => pullback.snd D.t (q ≫ a)
variable {A q i C} {h : pullback D.t (q ≫ a) ⟶ V}
  (hq : h ≫ q = actionPullbackMap D.t a q rfl ≫ A.act)
  (ha : i ≫ q ≫ a = c) (hi : actionPullbackMap D.t (q ≫ a) i ha ≫ h = C.act ≫ i)

include hq in
private theorem project {r : P ⟶ D.R} {x y : P ⟶ V} (e : Carries h r x y) :
    Carries A.act r (x ≫ q) (y ≫ q) := by
  obtain ⟨w,rfl⟩ := e
  have k := A.on_arrows (pullback.lift r x w ≫ actionPullbackMap D.t a q rfl)
  rw [Category.assoc,actionPullbackMap_fst,pullback.lift_fst,Category.assoc,
      actionPullbackMap_snd,pullback.lift_snd_assoc,Category.assoc,← hq,← Category.assoc] at k
  exact k

variable [AlgebraicGeometry.IsReduced V] [IsSeparated q] [IsDominant i]
include hq hi in
private theorem unit_lift : NormAction.unit D (q ≫ a) ≫ h = 𝟙 V := by
  have e : Carries h ((𝟙 V) ≫ (q ≫ a) ≫ D.unit) (𝟙 V) (NormAction.unit D (q ≫ a) ≫ h) := by
    rw [Category.id_comp]; exact ⟨by simp,rfl⟩
  apply ext_of_isDominant_of_isSeparated q _ i
  · have k := C.projects ha hi (C.unit (𝟙 W))
    have l := e.precomp i
    simp only [Category.id_comp,Category.comp_id,← ha,Category.assoc] at k l
    exact l.choose_spec.symm.trans k.choose_spec
  · have k := project hq e
    simp only [Category.assoc] at k
    exact A.unique k (by simpa only [Category.assoc] using A.unit (𝟙 V ≫ q))

include hq hi in
/-- The initial point of the pair may be any étale test. Neither the
transport nor the intermediate point is assumed étale. -/
private theorem pair_lift {r s : P ⟶ D.R} {x y z z' : P ⟶ V} [Etale x]
    (e : r ≫ D.t = s ≫ D.s) (hy : Carries h s x y) (hz : Carries h r y z)
    (hj : Carries h (D.join r s e) x z') : z' = z := by
  have := Smooth.isReduced x
  let v := pullback.fst x i
  let w := pullback.snd x i
  have : IsDominant v := isDominant_fst_of_isPullback_open
    (IsPullback.of_hasPullback x i) x.isOpenMap
  apply ext_of_isDominant_of_isSeparated q
    (A.unique (project hq hj) (A.cocycle e (project hq hy) (project hq hz))) v
  have hw : w ≫ i = v ≫ x := pullback.condition.symm
  obtain ⟨w',hw',h'⟩ := C.lift_graph ha hi hy v w hw
  obtain ⟨w'',hw'',h''⟩ := C.lift_graph ha hi hz v w' hw'
  have k := C.projects ha hi (C.cocycle (by simp only [Category.assoc,e]) h' h'')
  rw [hw,hw''] at k
  have l := hj.precomp v
  rw [D.pre_join] at l
  exact l.choose_spec.symm.trans k.choose_spec

include hq hi in
private theorem multiply_lift : NormAction.multiply D (q ≫ a) h (A.coverSource q h hq) ≫ h =
    pullback.fst (pullback.snd D.t (q ≫ a)) h ≫ h := by
  let u := pullback.fst T h
  let v := pullback.snd T h
  have t : Carries h F T h := ⟨pullback.condition, by rw [pullback.lift_fst_snd,Category.id_comp]⟩
  have k : Carries h (v ≫ F) (v ≫ T) (u ≫ T) := by
    rw [show u ≫ T = v ≫ h from pullback.condition]; exact t.precomp v
  have e : (u ≫ F) ≫ D.t = (v ≫ F) ≫ D.s := by
    rw [Category.assoc,pullback.condition,← Category.assoc,
      show u ≫ T = v ≫ h from pullback.condition,Category.assoc,A.coverSource q h hq,Category.assoc]
  exact pair_lift hq ha hi e k (t.precomp u)
    ⟨by rw [D.join_t,Category.assoc,pullback.condition,Category.assoc],rfl⟩
end Lift

/-- Integral lifting gives the operator on the entire arrow scheme. Its
unit and multiplication follow by dominance on the two universal tests.
In particular no injectivity of the anchor, or of the cover, is needed. -/
theorem extend [IsIntegralHom q] [AlgebraicGeometry.IsReduced V]
    [QuasiCompact i] [QuasiSeparated i] [IsDominant i]
    (li : IntegralLLP i) (hc : C.Equivariant A (i ≫ q)) :
    ∃! L : AtlasAction D (q ≫ a) (q ≫ π), L.Equivariant A q ∧ C.Equivariant L i := by
  have ha : i ≫ q ≫ a = c := (Category.assoc ..).symm.trans hc.anchor
  let k := actionPullbackMap D.t (q ≫ a) i ha
  let v := actionPullbackMap D.t a q rfl
  have sq := actionPullbackMap_square D.t (q ≫ a) i ha
  have lk : IntegralLLP k := li.base_change sq.flip
  have e : (C.act ≫ i) ≫ q = k ≫ v ≫ A.act := by
    dsimp only [k,v]
    rw [Category.assoc,← Category.assoc _ _ A.act,actionPullbackMap_comp,hc.operator]
  obtain ⟨h,hi,hq⟩ := lk.lift (i := q) (a := C.act ≫ i) (b := v ≫ A.act) e
  have hu := unit_lift hq ha hi
  have hm := multiply_lift hq ha hi
  refine ⟨A.cover q h hq hu hm, ⟨A.cover_equivariant q h hq hu hm,fun t ↦ C.projects ha hi t⟩, ?_⟩
  rintro G ⟨gq,gi⟩
  have : IsDominant k := isDominant_fst_of_isPullback_open sq (pullback.snd D.t (q ≫ a)).isOpenMap
  have := Smooth.isReduced (pullback.snd D.t (q ≫ a))
  have eq : G.act = h := ext_of_isDominant_of_isSeparated q
    ((gq.operator rfl).symm.trans hq.symm) k ((gi.operator ha).trans hi.symm)
  cases G
  cases eq
  rfl

#print axioms extend
end Positive.TheoremSix.Isolated.Etale50
