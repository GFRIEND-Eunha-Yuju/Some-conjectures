import WholeAtlasAction
import NormalActionLaws
import NormalDiagonal
import LiftedGroupoid

/-! # Action groupoids on the entire cover

For an object with an atlas action the source projection is a pullback
just as the target projection is. This uses invertibility of transport,
not joint injectivity of coordinates: a cover may have several sheets.
The resulting groupoid has finite diagonal over the specified base. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Positive.Active
namespace Positive.Whole.AtlasAction
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {S B X P : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
  (A : AtlasAction D a π)
local notation "F" => pullback.fst D.t a
local notation "T" => pullback.snd D.t a

theorem on_arrows (u : P ⟶ pullback D.t a) :
    Carries A.act (u ≫ F) (u ≫ T) (u ≫ A.act) := by
  refine ⟨by rw [Category.assoc, pullback.condition, Category.assoc], ?_⟩
  congr 1
  apply pullback.hom_ext <;> simp

theorem universal_carries : Carries A.act F T A.act :=
  ⟨pullback.condition, by rw [pullback.lift_fst_snd,Category.id_comp]⟩

variable [GroupoidLaws D]

/-- The arrow with prescribed source is obtained by lifting the inverse
at its target and applying the original arrow. -/
theorem source_cartesian : IsPullback F A.act D.s a := by
  refine IsPullback.mk' A.source.symm ?_ ?_
  · intro P u v hr hy
    apply pullback.hom_ext hr
    have k := A.reverse (A.on_arrows u)
    rw [hr,hy] at k
    exact A.unique k (A.reverse (A.on_arrows v))
  · intro P r y e
    have h : (r ≫ D.inv) ≫ D.t = y ≫ a := by rw [Category.assoc,D.inv_t,e]
    let x := pullback.lift (r ≫ D.inv) y h ≫ A.act
    have k : Carries A.act (r ≫ D.inv) y x := ⟨h,rfl⟩
    have ex : r ≫ D.t = x ≫ a := by
      rw [(A.ends k).2.1, Category.assoc, D.inv_s]
    let z := pullback.lift r x ex ≫ A.act
    have hz : Carries A.act r x z := ⟨ex,rfl⟩
    have w := A.cocycle (by simp : r ≫ D.t = (r ≫ D.inv) ≫ D.s) k hz
    rw [GroupoidLaws.inverse, ← Category.assoc, e, Category.assoc] at w
    exact ⟨pullback.lift r x ex,pullback.lift_fst ..,A.unique w (A.unit y)⟩

theorem source_etale : Etale A.act :=
  MorphismProperty.of_isPullback (P := @Etale) A.source_cartesian D.sourceEtale

omit [GroupoidLaws D] in
theorem action_product : NormAction.multiply D a A.act A.source ≫ A.act =
    pullback.fst T A.act ≫ A.act := by
  let v := pullback.snd T A.act
  let u := pullback.fst T A.act
  have k : Carries A.act (v ≫ F) (v ≫ T) (u ≫ T) := by
    rw [show u ≫ T = v ≫ A.act from pullback.condition]
    exact A.on_arrows _
  have e : (u ≫ F) ≫ D.t = (v ≫ F) ≫ D.s := by
    rw [Category.assoc,pullback.condition,← Category.assoc,
      show u ≫ T = v ≫ A.act from pullback.condition, Category.assoc,A.source,Category.assoc]
  exact A.unique (x := v ≫ T) (r := D.join _ _ e)
    ⟨by rw [D.join_t,Category.assoc,pullback.condition,Category.assoc],rfl⟩
    (A.cocycle e k (A.on_arrows u))

variable [IsSeparated π] (b : B ⟶ S) (h : a ≫ D.p = π ≫ b)

/-- No assumption on separation of the arithmetic base is necessary. -/
def groupoid : Atlas B where
  U := X
  R := pullback D.t a
  p := π
  s := A.act
  t := T
  «over» := A.over
  finite := normalDiagonal_finite_of_over D a π b h A.act A.over A.source
  sourceEtale := A.source_etale
  targetEtale := by infer_instance
  unit := NormAction.unit D a
  inv := NormAction.reverse D a A.act A.source
  unit_s := by
    have k := A.unit (𝟙 X)
    rw [Category.id_comp] at k
    exact k.choose_spec
  unit_t := pullback.lift_snd ..
  inv_s := (A.reverse A.universal_carries).choose_spec
  inv_t := pullback.lift_snd ..
  mul := NormAction.multiply D a A.act A.source
  mul_s := A.action_product
  mul_t := pullback.lift_snd ..

theorem groupoid_laws : GroupoidLaws (A.groupoid b h) := by
  apply GroupoidLaws.of_target_isPullback (D := D) (r := F) (u := a)
    (IsPullback.of_hasPullback D.t a) A.source
    (pullback.lift_fst ..) (pullback.lift_fst ..)
  exact pullback.lift_fst ..

#print axioms source_cartesian
#print axioms groupoid
#print axioms groupoid_laws
end
end Positive.Whole.AtlasAction
