import WholeActionGroupoid
import PositiveActionPullback

/-! # Pulling an atlas action back along its base

The arrow acts on the old coordinate and fixes the new base coordinate.
The pullback, not monicity of either projection, determines the new output.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole.AtlasAction
noncomputable section

variable {S B B' X X' P : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
  (A : AtlasAction D a π)

/-- Regard the same action over a further base. This lets `Equivariant` compare
an action over `B'` with one over `B` without changing either transport. -/
def compBase (f : B ⟶ B') : AtlasAction D a (π ≫ f) where
  act := A.act
  source := A.source
  «over» := by rw [← Category.assoc, A.over, Category.assoc]
  unit := A.unit
  cocycle := A.cocycle

variable {u : X' ⟶ X} {π' : X' ⟶ B'} {t : B' ⟶ B} (sq : IsPullback u π' π t)
  {r : P ⟶ D.R} {x y : P ⟶ X'}

local notation "K" => actionPullbackMap D.t a u rfl
local notation "T" => pullback.snd D.t (u ≫ a)

private def baseChangeMap : pullback D.t (u ≫ a) ⟶ X' :=
  sq.lift (K ≫ A.act) (T ≫ π') (by
    rw [Category.assoc, A.over, actionPullbackMap_snd_assoc, sq.w, Category.assoc])

private theorem baseChangeMap_fst : A.baseChangeMap sq ≫ u = K ≫ A.act :=
  sq.lift_fst _ _ _

private theorem baseChangeMap_snd : A.baseChangeMap sq ≫ π' = T ≫ π' :=
  sq.lift_snd _ _ _

/-- Check the graph before constructing the action laws, so both laws can be
proved on the two coordinates separately. -/
private theorem carries_baseChangeMap_iff :
    Carries (A.baseChangeMap sq) r x y ↔
      Carries A.act r (x ≫ u) (y ≫ u) ∧ y ≫ π' = x ≫ π' := by
  have lift (e : r ≫ D.t = x ≫ u ≫ a) :
      Carries A.act r (x ≫ u) ((pullback.lift r x e ≫ A.baseChangeMap sq) ≫ u) ∧
        (pullback.lift r x e ≫ A.baseChangeMap sq) ≫ π' = x ≫ π' := by
    constructor
    · rw [Category.assoc, A.baseChangeMap_fst sq]
      have h := A.pre (A.on_arrows K) (pullback.lift r x e)
      rwa [actionPullbackMap_fst, actionPullbackMap_snd, pullback.lift_fst,
        pullback.lift_snd_assoc] at h
    · rw [Category.assoc, A.baseChangeMap_snd sq, pullback.lift_snd_assoc]
  constructor
  · rintro ⟨e, rfl⟩
    exact lift e
  · rintro ⟨h, hπ⟩
    have e : r ≫ D.t = x ≫ u ≫ a := by rw [← Category.assoc]; exact (A.ends h).1
    obtain ⟨hu, hb⟩ := lift e
    exact ⟨e, sq.hom_ext (A.unique hu h) (hb.trans hπ.symm)⟩

/-- The action on any specified cartesian base change, over the new base. -/
def baseChange : AtlasAction D (u ≫ a) π' where
  act := A.baseChangeMap sq
  source := by
    rw [← Category.assoc, A.baseChangeMap_fst sq, Category.assoc, A.source,
      actionPullbackMap_fst_assoc]
  «over» := A.baseChangeMap_snd sq
  unit := by
    intro P x
    refine (A.carries_baseChangeMap_iff sq).mpr ⟨?_, rfl⟩
    simpa only [Category.assoc] using A.unit (x ≫ u)
  cocycle := by
    intro P r s x y z e h k
    rw [A.carries_baseChangeMap_iff sq] at h k ⊢
    exact ⟨A.cocycle e h.1 k.1, k.2.trans h.2⟩

/-- The action square on the universal arrow scheme. -/
@[reassoc] theorem baseChange_act_u :
    (A.baseChange sq).act ≫ u = K ≫ A.act :=
  A.baseChangeMap_fst sq

/-- On an arbitrary test scheme the projected transport must agree, and the
new base point must be unchanged. The latter cannot in general be omitted. -/
theorem carries_baseChange_iff :
    Carries (A.baseChange sq).act r x y ↔
      Carries A.act r (x ≫ u) (y ≫ u) ∧ y ≫ π' = x ≫ π' :=
  A.carries_baseChangeMap_iff sq

/-- The first projection is equivariant over the original base. -/
theorem baseChange_equivariant : ((A.baseChange sq).compBase t).Equivariant A u := by
  intro P r x y h
  exact ((A.carries_baseChange_iff sq).mp h).1

/-- Equivariance of `u` determines the entire action over `π'`, not merely its
projection to the original scheme. -/
theorem baseChange_unique (C : AtlasAction D (u ≫ a) π') (hC : (C.compBase t).Equivariant A u) :
    C = A.baseChange sq := by
  have hc : Carries (A.baseChange sq).act (pullback.fst D.t (u ≫ a)) T C.act :=
    (A.carries_baseChange_iff sq).mpr ⟨hC C.universal_carries, C.over⟩
  have he := (A.baseChange sq).unique hc (A.baseChange sq).universal_carries
  suffices ∀ E : AtlasAction D (u ≫ a) π', C.act = E.act → C = E from this _ he
  intro E
  cases C
  cases E
  rw [AtlasAction.mk.injEq]
  exact id

include sq in
/-- Existence and uniqueness with only the cartesian square as input. -/
theorem existsUnique_baseChange :
    ∃! C : AtlasAction D (u ≫ a) π', (C.compBase t).Equivariant A u :=
  ⟨A.baseChange sq, A.baseChange_equivariant sq, A.baseChange_unique sq⟩

#print axioms compBase
#print axioms baseChange
#print axioms baseChange_act_u
#print axioms carries_baseChange_iff
#print axioms baseChange_equivariant
#print axioms baseChange_unique
#print axioms existsUnique_baseChange

end
end Positive.Whole.AtlasAction
