import WholeAtlasAction

/-! # Scheme-valued saturation of a node (§3.2) -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole

variable {S B X : Scheme.{0}}

/-- Over each fixed base point, lifting an arrow's target is equivalent to
lifting its source. The test scheme need not be reduced. -/
def NodeSaturated (D : Atlas S) (a : X ⟶ D.U) (π : X ⟶ B) : Prop :=
  ∀ {P : Scheme.{0}} (r : P ⟶ D.R) (t : P ⟶ B),
    (∃ x : P ⟶ X, x ≫ a = r ≫ D.t ∧ x ≫ π = t) ↔
    ∃ x : P ⟶ X, x ≫ a = r ≫ D.s ∧ x ≫ π = t

private theorem lift_ends {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
    {h : pullback D.t a ⟶ X} (hπ : h ≫ π = pullback.snd D.t a ≫ π)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s)
    {P : Scheme.{0}} {r : P ⟶ D.R} {x : P ⟶ X} (e : r ≫ D.t = x ≫ a) :
    (pullback.lift r x e ≫ h) ≫ a = r ≫ D.s ∧
    (pullback.lift r x e ≫ h) ≫ π = x ≫ π := by
  constructor
  · rw [Category.assoc, ha, pullback.lift_fst_assoc]
  · rw [Category.assoc, hπ, pullback.lift_snd_assoc]

/-- Testing saturation on the pullback itself gives a single action morphism.
Conversely, the inverse arrow supplies transport in the other direction. -/
theorem nodeSaturated_iff (D : Atlas S) [GroupoidLaws D] (a : X ⟶ D.U) (π : X ⟶ B) :
    NodeSaturated D a π ↔ HasAction D a π := by
  constructor
  · intro hs
    obtain ⟨h, ha, hπ⟩ := (hs (pullback.fst D.t a) (pullback.snd D.t a ≫ π)).mp
      ⟨pullback.snd D.t a, pullback.condition.symm, rfl⟩
    exact ⟨h, hπ, ha⟩
  · rintro ⟨h, hπ, ha⟩ P r t
    have transport (q : P ⟶ D.R) :
        (∃ x : P ⟶ X, x ≫ a = q ≫ D.t ∧ x ≫ π = t) →
        ∃ y : P ⟶ X, y ≫ a = q ≫ D.s ∧ y ≫ π = t := by
      rintro ⟨x, hx, rfl⟩
      exact ⟨pullback.lift q x hx.symm ≫ h, lift_ends hπ ha hx.symm⟩
    refine ⟨transport r, ?_⟩
    simpa only [Category.assoc, D.inv_t, D.inv_s] using transport (r ≫ D.inv)

/-- Joint injectivity on test points makes the action laws follow from the
endpoint and base equations. -/
theorem atlasAction_of_saturated (D : Atlas S) [GroupoidLaws D] (a : X ⟶ D.U) (π : X ⟶ B)
    (sep : ∀ {P : Scheme.{0}} (x y : P ⟶ X),
      x ≫ a = y ≫ a → x ≫ π = y ≫ π → x = y)
    (hs : NodeSaturated D a π) : Nonempty (AtlasAction D a π) := by
  obtain ⟨h, hπ, ha⟩ := (nodeSaturated_iff D a π).mp hs
  have carries_iff {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X} :
      Carries h r x y ↔ r ≫ D.t = x ≫ a ∧ y ≫ a = r ≫ D.s ∧ y ≫ π = x ≫ π := by
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e, lift_ends hπ ha e⟩
    · rintro ⟨e, es, eb⟩
      obtain ⟨hs', hb'⟩ := lift_ends hπ ha e
      exact ⟨e, sep _ _ (hs'.trans es.symm) (hb'.trans eb.symm)⟩
  refine ⟨⟨h, ha, hπ, ?_, ?_⟩⟩
  · intro P x
    apply carries_iff.mpr
    simp only [Category.assoc, D.unit_t, D.unit_s, Category.comp_id, and_self]
  · intro P r s x y z e hxy hyz
    obtain ⟨et, _, hy⟩ := carries_iff.mp hxy
    obtain ⟨_, es, hz⟩ := carries_iff.mp hyz
    exact carries_iff.mpr ⟨(D.join_t r s e).trans et, es.trans (D.join_s r s e).symm,
      hz.trans hy⟩

#print axioms nodeSaturated_iff
#print axioms atlasAction_of_saturated

end Positive.Whole
