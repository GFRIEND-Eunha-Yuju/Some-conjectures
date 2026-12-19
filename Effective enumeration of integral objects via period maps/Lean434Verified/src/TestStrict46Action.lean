import TestStrict46Transport
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration Positive.Resolved
open Q478.Res Q478.Res.Glue
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open Frame44
open Part.Arrows
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)
open Whole
variable {Y : SchFT ℂ} {q : Y ⟶ model A.N.π}
  (e : pullback (source E) q ≅ pullback (target E) q)
  (he : e.hom ≫ pullback.fst (target E) q = pullback.fst (source E) q)
  (b : pullback B.t (q.hom ≫ A.q) ⟶ Y.X)
  (hb : (toFrame E q).hom ≫ b = (e.inv ≫ pullback.snd (source E) q).hom)
  (sb : b ≫ q.hom ≫ A.q = pullback.fst B.t (q.hom ≫ A.q) ≫ B.s)
  (Q : PairResolution E) (laws : SchemeLaws Q e he)

include hb sb laws in
/-- Strict laws descend along the unit and pair comparisons. -/
theorem frame_action [Etale q.hom] (ob : b ≫ Y.π = (frameChart q).π) :
    ∃ D : AtlasAction B (q.hom ≫ A.q) Y.π, D.act = b := by
  have : Smooth (model A.N.π).π := inferInstanceAs (Smooth A.N.π)
  have : Smooth Y.π := by rw [← q.over]; infer_instance
  let j := (unitArrow E).hom ≫ E.v
  let k := Q.b.hom ≫ E.v
  let w := pullback.fst j q.hom
  let y := pullback.snd j q.hom
  let u := pullback.fst k q.hom
  let x := pullback.snd k q.hom
  have : IsDominant j := unit_dom E
  have : IsDominant y := isDominant_fst_of_isPullback_open
    (IsPullback.of_hasPullback j q.hom).flip q.hom.isOpenMap
  have := pair_dom E Q
  have du := up_dom (pair_lift E Q) (IsPullback.of_hasPullback k q.hom)
  have h : (u ≫ Q.p.hom) ≫ pairEnd I = x ≫ q.hom ≫ A.q := by
    rw [Category.assoc u Q.p.hom,pair_lift E Q,← Category.assoc u k,
      show u ≫ k = x ≫ q.hom from pullback.condition,Category.assoc x]
  have : IsDominant (pullback.lift (u ≫ Q.p.hom) x h) := du
  exact action b sb (π := Y.π) ob y
    (frame_unit E e he b hb Q laws w y pullback.condition.symm) _ _ h
    (frame_pair E e he b hb sb Q laws u x pullback.condition.symm)

section Strict
variable (C : AtlasAction B A.q A.N.π)

/-- The same map of frames is recovered over *every* scheme-valued
resolved arrow, not just over the generic comparison open. -/
def Extends (D : AtlasAction B (q.hom ≫ A.q) Y.π) : Prop :=
  ∀ {W : Scheme.{0}} (r : W ⟶ E.T.Y) (x : W ⟶ Y.X) (h : x ≫ q.hom = r ≫ E.u),
    Whole.Carries D.act (r ≫ E.d) (run e r x h) x

theorem equiv (D : AtlasAction B (q.hom ≫ A.q) Y.π)
    (eq : D.act ≫ q.hom = (baseChange q).hom ≫ C.act) : D.Equivariant C q.hom := by
  intro W r x y k
  obtain ⟨h,rfl⟩ := k
  let i := pullback.lift r x h
  have h' : r ≫ B.t = (x ≫ q.hom) ≫ A.q := h.trans (Category.assoc ..).symm
  have j : pullback.lift r (x ≫ q.hom) h' = i ≫ (baseChange q).hom := by
    change _ = i ≫ down B.t A.q q.hom
    apply pullback.hom_ext <;> simp only [i,down,Category.assoc,pullback.lift_fst,
      pullback.lift_snd,pullback.lift_snd_assoc]
  exact ⟨h',by rw [j,Category.assoc i,← eq,Category.assoc]⟩

include laws in
/-- There is no additional obstruction for the finite étale frame cover
once the modification carries its action. `forced` supplies agreement with E. -/
theorem strict_over [Etale q.hom] [IsFinite q.hom] :
    ∃ D : AtlasAction B (q.hom ≫ A.q) Y.π, D.Equivariant C q.hom ∧ Extends E e D ∧
      (toFrame E q).hom ≫ D.act = (e.inv ≫ pullback.snd (source E) q).hom := by
  obtain ⟨b,hb,ob,eq⟩ := frame_map E e he C.act (forced E C.act C.source) C.over
  have sb : b ≫ q.hom ≫ A.q = pullback.fst B.t (q.hom ≫ A.q) ≫ B.s := by
    rw [← Category.assoc b,eq,Category.assoc _ C.act,C.source]
    exact pullback.lift_fst_assoc ..
  obtain ⟨D,rfl⟩ := frame_action E e he b hb sb Q laws ob
  exact ⟨D,equiv C D eq,fun r x h ↦ frame_forward E e he D.act hb r x h,hb⟩
end Strict

section Double
variable {X : Scheme.{0}} {a : X ⟶ B.U} {π : X ⟶ Sp ℂ} (C : AtlasAction B a π)

/-- Actual double pullback isomorphism, in target-to-source orientation. -/
def arrowIso [GroupoidLaws B] : pullback B.t a ≅ pullback B.s a :=
  C.source_cartesian.isoPullback

theorem arrowIso_spec [GroupoidLaws B] :
    (arrowIso C).hom ≫ pullback.fst B.s a = pullback.fst B.t a ∧
    (arrowIso C).hom ≫ pullback.snd B.s a = C.act := by
  constructor <;> simp only [arrowIso,IsPullback.isoPullback_hom_fst,IsPullback.isoPullback_hom_snd]
end Double
end Positive.TheoremSix.Isolated.Strict46
