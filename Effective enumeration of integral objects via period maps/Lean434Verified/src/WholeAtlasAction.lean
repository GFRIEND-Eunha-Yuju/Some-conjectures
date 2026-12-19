import CechAtlas
import PositiveSpreadDiagram

/-! # Atlas descent for the modifications and covers of Definition 3.1

We work on all scheme-valued tests, not just closed points. The action is
contravariant: an arrow ending over `x` carries `x` to its source. The
identity and cocycle imply invertibility; there is no freeness assumption. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {S B X Y P Q : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}

/-- The graph of the arrow action evaluated on a scheme-valued point. -/
def Carries (h : pullback D.t a ⟶ X) (r : P ⟶ D.R) (x y : P ⟶ X) : Prop :=
  ∃ e : r ≫ D.t = x ≫ a, pullback.lift r x e ≫ h = y

structure AtlasAction (D : Atlas S) (a : X ⟶ D.U) (π : X ⟶ B) where
  act : pullback D.t a ⟶ X
  source : act ≫ a = pullback.fst D.t a ≫ D.s
  over : act ≫ π = pullback.snd D.t a ≫ π
  unit : ∀ {P : Scheme.{0}} (x : P ⟶ X), Carries act (x ≫ a ≫ D.unit) x x
  cocycle : ∀ {P : Scheme.{0}} {r s : P ⟶ D.R} {x y z : P ⟶ X} (e : r ≫ D.t = s ≫ D.s),
    Carries act s x y → Carries act r y z → Carries act (D.join r s e) x z

namespace AtlasAction
variable (A : AtlasAction D a π) {r : P ⟶ D.R} {x y z : P ⟶ X}

theorem unique (h : Carries A.act r x y) (k : Carries A.act r x z) : y = z := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  rfl

theorem ends (h : Carries A.act r x y) :
    r ≫ D.t = x ≫ a ∧ y ≫ a = r ≫ D.s ∧ y ≫ π = x ≫ π := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by rw [Category.assoc, A.source, pullback.lift_fst_assoc],
    by rw [Category.assoc, A.over, pullback.lift_snd_assoc]⟩

theorem pre (h : Carries A.act r x y) (u : Q ⟶ P) :
    Carries A.act (u ≫ r) (u ≫ x) (u ≫ y) := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨by simp only [Category.assoc, e], ?_⟩
  rw [← Category.assoc u (pullback.lift r x e) A.act]
  congr 1
  apply pullback.hom_ext <;> simp

/-- Both orientations are obtained from one action and its cocycle. -/
theorem reverse [GroupoidLaws D] (h : Carries A.act r x y) :
    Carries A.act (r ≫ D.inv) y x := by
  obtain ⟨et,es,_⟩ := A.ends h
  have eq : (r ≫ D.inv) ≫ D.t = y ≫ a := by simp [es]
  let z := pullback.lift (r ≫ D.inv) y eq ≫ A.act
  have hr : Carries A.act (r ≫ D.inv) y z := ⟨eq,rfl⟩
  have k := A.cocycle (by simp : (r ≫ D.inv) ≫ D.t = r ≫ D.s) h hr
  rw [GroupoidLaws.inverse', ← Category.assoc, et, Category.assoc] at k
  exact ⟨eq,A.unique k (A.unit x)⟩

/-- Descent of an open is equality of the two inverse images on the arrow
scheme. For a nontrivial cover this refers to the action on the cover. -/
def Saturated (L : X.Opens) : Prop :=
  A.act ⁻¹ᵁ L = pullback.snd D.t a ⁻¹ᵁ L

/-- Invariance is an equality on arbitrary tests, including nonreduced tests. -/
def Invariant (L : X.Opens) (g : L.toScheme ⟶ Y) : Prop :=
  ∀ {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ L.toScheme},
    Carries A.act r (x ≫ L.ι) (y ≫ L.ι) → y ≫ g = x ≫ g

def Equivariant {b : Y ⟶ D.U} {ρ : Y ⟶ B} (C : AtlasAction D b ρ) (f : X ⟶ Y) : Prop :=
  ∀ {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X},
    Carries A.act r x y → Carries C.act r (x ≫ f) (y ≫ f)

/-- Saturation gives a morphism on the entire arrow scheme over the open.
It is not enough to choose a lift on geometric points. -/
theorem open_lift (L : X.Opens) (hs : A.Saturated L) :
    ∃ h : pullback D.t (L.ι ≫ a) ⟶ L.toScheme,
      Carries A.act (pullback.fst D.t (L.ι ≫ a)) (pullback.snd D.t (L.ι ≫ a) ≫ L.ι) (h ≫ L.ι) := by
  let r := pullback.fst D.t (L.ι ≫ a)
  let x := pullback.snd D.t (L.ι ≫ a)
  have e : r ≫ D.t = (x ≫ L.ι) ≫ a := by rw [Category.assoc]; exact pullback.condition
  let u := pullback.lift r (x ≫ L.ι) e
  have sub : Set.range (u ≫ A.act) ⊆ Set.range L.ι := by
    rw [L.range_ι]
    rintro _ ⟨z, rfl⟩
    change u z ∈ A.act ⁻¹ᵁ L
    rw [show A.act ⁻¹ᵁ L = _ from hs]
    change (u ≫ pullback.snd D.t a) z ∈ L
    rw [pullback.lift_snd]
    exact (x z).property
  exact ⟨IsOpenImmersion.lift L.ι (u ≫ A.act) sub, e, (IsOpenImmersion.lift_fac ..).symm⟩

theorem invariant_lift (L : X.Opens) (hs : A.Saturated L) (g : L.toScheme ⟶ Y)
    (hg : A.Invariant L g) : ∃ h : pullback D.t (L.ι ≫ a) ⟶ L.toScheme,
      h ≫ L.ι ≫ a = pullback.fst D.t (L.ι ≫ a) ≫ D.s ∧
      h ≫ L.ι ≫ π = pullback.snd D.t (L.ι ≫ a) ≫ L.ι ≫ π ∧
      h ≫ g = pullback.snd D.t (L.ι ≫ a) ≫ g := by
  obtain ⟨h,k⟩ := A.open_lift L hs
  refine ⟨h, ?_, ?_, hg k⟩
  · simpa only [Category.assoc] using (A.ends k).2.1
  · simpa only [Category.assoc] using (A.ends k).2.2

end AtlasAction
#print axioms AtlasAction.reverse
#print axioms AtlasAction.pre
#print axioms AtlasAction.invariant_lift
end
end Positive.Whole
