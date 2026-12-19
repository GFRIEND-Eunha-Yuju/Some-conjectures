import WholeActionGroupoid
import PositiveActionPullback
import GaloisMatchCover

/-! # Reflection of the action laws by faithfully flat maps

After spreading a morphism on the universal arrows, there is no need to
spread either action law, even if the stabilizers act nontrivially. Lift the
input of a composable pair only once, apply the upstairs law, then cancel a
faithfully flat map of test schemes. No reducedness is used. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {S B B' X X' P P' : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {a' : X' ⟶ D.U}
  {π : X ⟶ B} {π' : X' ⟶ B'} {u : X' ⟶ X} {t : B' ⟶ B}
  {g : pullback D.t a ⟶ X} {r s : P ⟶ D.R} {x y z : P ⟶ X}

theorem Carries.precomp (h : Carries g r x y) (v : P' ⟶ P) :
    Carries g (v ≫ r) (v ≫ x) (v ≫ y) := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨by simp only [Category.assoc,e],?_⟩
  rw [← Category.assoc v (pullback.lift r x e) g]
  congr 1
  apply pullback.hom_ext <;> simp

theorem Carries.cancel (v : P' ⟶ P) [Epi v]
    (h : Carries g (v ≫ r) (v ≫ x) (v ≫ y)) : Carries g r x y := by
  obtain ⟨e,k⟩ := h
  have e' : r ≫ D.t = x ≫ a := (cancel_epi v).mp (by simp only [← Category.assoc,e])
  refine ⟨e',(cancel_epi v).mp ?_⟩
  rw [← Category.assoc,← k]
  congr 1
  apply pullback.hom_ext <;> simp

namespace AtlasAction
variable (A : AtlasAction D a' π') (ha : u ≫ a = a')
  (hm : actionPullbackMap D.t a u ha ≫ g = A.act ≫ u)

include hm in
theorem projects {x' y' : P ⟶ X'} (h : Carries A.act r x' y') :
    Carries g r (x' ≫ u) (y' ≫ u) := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨by rw [Category.assoc,ha,e],?_⟩
  rw [Category.assoc (pullback.lift r x' e) A.act u,← hm,← Category.assoc (pullback.lift r x' e) _ g]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc,actionPullbackMap_fst,
    actionPullbackMap_snd,pullback.lift_fst,pullback.lift_snd,pullback.lift_snd_assoc]

include hm in
theorem lift_graph (h : Carries g r x y) (v : P' ⟶ P) (w : P' ⟶ X') (hw : w ≫ u = v ≫ x) :
    ∃ w' : P' ⟶ X', w' ≫ u = v ≫ y ∧ Carries A.act (v ≫ r) w w' := by
  have e : (v ≫ r) ≫ D.t = w ≫ a' := by
    rw [← ha,← Category.assoc,hw,Category.assoc,Category.assoc,h.choose]
  let l := pullback.lift (v ≫ r) w e ≫ A.act
  have hl : Carries A.act (v ≫ r) w l := ⟨e,rfl⟩
  refine ⟨l,?_,hl⟩
  have k := A.projects ha hm hl
  rw [hw] at k
  exact k.choose_spec.symm.trans (h.precomp v).choose_spec

include hm in
theorem reflect [Surjective u] [Flat u] (ht : u ≫ π = π' ≫ t) :
    ∃ C : AtlasAction D a π, C.act = g ∧
      ∀ {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X'},
        Carries A.act r x y → Carries C.act r (x ≫ u) (y ≫ u) := by
  let b := actionPullbackMap D.t a u ha
  have sq := actionPullbackMap_square D.t a u ha
  have : Flat b := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  have : Epi b := Flat.epi_of_flat_of_surjective b
  have hs : g ≫ a = pullback.fst D.t a ≫ D.s := by
    apply (cancel_epi b).mp
    unfold b
    rw [← Category.assoc,hm,Category.assoc,ha,A.source,actionPullbackMap_fst_assoc]
  have hp : g ≫ π = pullback.snd D.t a ≫ π := by
    apply (cancel_epi b).mp
    unfold b
    rw [← Category.assoc,hm,Category.assoc,ht,← Category.assoc,A.over,
      actionPullbackMap_snd_assoc,Category.assoc,ht]
  refine ⟨⟨g,hs,hp,?_,?_⟩,rfl,fun h => A.projects ha hm h⟩
  · intro P x
    let v := pullback.fst x u
    let w := pullback.snd x u
    have : Epi v := Flat.epi_of_flat_of_surjective v
    have hw : w ≫ u = v ≫ x := pullback.condition.symm
    apply Carries.cancel v
    have k := A.projects ha hm (A.unit w)
    rw [← ha,Category.assoc u a,← Category.assoc w u,hw,Category.assoc] at k
    exact k
  · intro P r s x y z e hy hz
    let v := pullback.fst x u
    let w := pullback.snd x u
    have : Epi v := Flat.epi_of_flat_of_surjective v
    have hw : w ≫ u = v ≫ x := pullback.condition.symm
    obtain ⟨w',hw',h'⟩ := A.lift_graph ha hm hy v w hw
    obtain ⟨w'',hw'',h''⟩ := A.lift_graph ha hm hz v w' hw'
    have e' : (v ≫ r) ≫ D.t = (v ≫ s) ≫ D.s := by simp only [Category.assoc,e]
    have k := A.projects ha hm (A.cocycle e' h' h'')
    rw [hw,hw''] at k
    apply Carries.cancel v
    rw [D.pre_join]
    exact k

include hm in
theorem reflect_field {K L : Type} [Field K] [Field L] {i : K →+* L}
    {ρ : X ⟶ Sp K} {ρ' : X' ⟶ Sp L}
    (sq : IsPullback u ρ' ρ (Sp.map i)) (ht : u ≫ π = π' ≫ t) :
    ∃ C : AtlasAction D a π, C.act = g ∧
      ∀ {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X'},
        Carries A.act r x y → Carries C.act r (x ≫ u) (y ≫ u) := by
  obtain ⟨_,hs,hf⟩ := field_fpqc i
  have : Surjective u := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hs
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) sq.flip hf
  exact A.reflect ha hm ht

#print axioms projects
#print axioms lift_graph
#print axioms reflect
#print axioms reflect_field
end AtlasAction
end
end Positive.Whole
