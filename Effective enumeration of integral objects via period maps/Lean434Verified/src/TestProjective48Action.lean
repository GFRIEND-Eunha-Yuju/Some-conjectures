import TestProjective48Tower
import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective

/-! # Scheme-valued descent on a blowup of an invariant centre

Construct the action before extending scalars. Cartier pullback is used only on
flat projections of the universal test diagrams, never on arbitrary test points.
The universal equations then give a strict action even on nonreduced tests. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Positive.Active
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
namespace Positive.Whole.AtlasAction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S W X Y P : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ W}
  (A : AtlasAction D a π) {K : X.IdealSheafData} {p : Y ⟶ X}

/-- Equality of the *ideals*, not just the sets of exceptional points. -/
def StableCentre (K : X.IdealSheafData) : Prop :=
  K.comap A.act = K.comap (pullback.snd D.t a)

theorem centre_transport (h : A.StableCentre K) {r : P ⟶ D.R} {x y : P ⟶ X}
    (c : Carries A.act r x y) : K.comap y = K.comap x := by
  obtain ⟨e,rfl⟩ := c
  rw [comap_comp,show K.comap A.act = _ from h,← comap_comp,pullback.lift_snd]

local notation "F" => pullback.fst D.t (p ≫ a)
local notation "T" => pullback.snd D.t (p ≫ a)

theorem blowup_action (hp : K.IsBlowup p) (h : A.StableCentre K) :
    ∃ B : AtlasAction D (p ≫ a) (p ≫ π), B.Equivariant A p := by
  have e : (F) ≫ D.t = ((T) ≫ p) ≫ a := by rw [Category.assoc]; exact pullback.condition
  let z := pullback.lift (F) ((T) ≫ p) e ≫ A.act
  have c : Carries A.act (F) ((T) ≫ p) z := ⟨e,rfl⟩
  have hc : (K.comap z).IsCartier := by
    rw [A.centre_transport h c,comap_comp]; exact hp.isCartier.comap _
  let m := hp.lift z hc
  have fac : m ≫ p = z := hp.lift_fac ..
  have hs : m ≫ p ≫ a = (F) ≫ D.s := by rw [← Category.assoc,fac]; exact (A.ends c).2.1
  have ho : m ≫ p ≫ π = (T) ≫ p ≫ π := by
    rw [← Category.assoc,fac,(A.ends c).2.2,Category.assoc]
  have lift {Q : Scheme.{0}} (x : Q ⟶ pullback D.t (p ≫ a)) :
      Carries A.act (x ≫ F) ((x ≫ T) ≫ p) ((x ≫ m) ≫ p) := by
    rw [Category.assoc,Category.assoc,fac]; exact A.pre c x
  have hu : NormAction.unit D (p ≫ a) ≫ m = 𝟙 Y := by
    have l := lift (NormAction.unit D (p ≫ a))
    rw [NormAction.unit,pullback.lift_fst,pullback.lift_snd,Category.id_comp] at l
    have unit := A.unit p
    rw [← Category.assoc p] at unit
    exact hp.unique hp.isCartier (A.unique l unit) (Category.id_comp p)
  have hm : NormAction.multiply D (p ≫ a) m hs ≫ m = pullback.fst (T) m ≫ m := by
    let u := pullback.fst (T) m
    let v := pullback.snd (T) m
    have k := lift v
    rw [show v ≫ m = u ≫ (T) from pullback.condition.symm] at k
    have ee : (u ≫ F) ≫ D.t = (v ≫ F) ≫ D.s := by
      rw [Category.assoc,pullback.condition,← Category.assoc,
        show u ≫ (T) = v ≫ m from pullback.condition, Category.assoc,hs,Category.assoc]
    have l := lift (NormAction.multiply D (p ≫ a) m hs)
    rw [NormAction.multiply,pullback.lift_fst,pullback.lift_snd] at l
    have hz : (K.comap ((u ≫ m) ≫ p)).IsCartier := by
      rw [A.centre_transport h (lift u),A.centre_transport h k,comap_comp]
      exact hp.isCartier.comap _
    exact hp.unique hz (A.unique l (A.cocycle ee k (lift u))) rfl
  refine ⟨ofDiagrams m ho hs hu hm,?_⟩
  rintro Q r x y ⟨w,rfl⟩
  have l := lift (pullback.lift r x w)
  rw [pullback.lift_fst,pullback.lift_snd] at l
  exact l

#print axioms centre_transport
#print axioms blowup_action
end
end Positive.Whole.AtlasAction
