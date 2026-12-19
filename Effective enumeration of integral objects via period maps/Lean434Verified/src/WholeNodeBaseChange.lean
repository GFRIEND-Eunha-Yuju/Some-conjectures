import WholeNodeSaturation

/-! # Base change of saturated nodes and their atlas actions -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole

variable {S B F X XF : Scheme.{0}} {D : Atlas S} {α : X ⟶ D.U}
  {π : X ⟶ B} {u : XF ⟶ X} {πF : XF ⟶ F} {b : F ⟶ B}

/-- Over a fixed `F`-point, lifting either endpoint amounts to lifting it over the
corresponding `B`-point. No restriction on the test scheme or base change is needed. -/
theorem NodeSaturated.baseChange (hs : NodeSaturated D α π) (sq : IsPullback u πF π b) :
    NodeSaturated D (u ≫ α) πF := by
  intro P r t
  have lift_iff (a : P ⟶ D.U) :
      (∃ y : P ⟶ XF, y ≫ u ≫ α = a ∧ y ≫ πF = t) ↔
      ∃ x : P ⟶ X, x ≫ α = a ∧ x ≫ π = t ≫ b := by
    constructor
    · rintro ⟨y, hy, ht⟩
      refine ⟨y ≫ u, by rw [Category.assoc, hy], ?_⟩
      rw [Category.assoc, sq.w, ← Category.assoc, ht]
    · rintro ⟨x, hx, he⟩
      exact ⟨sq.lift x t he, (sq.lift_fst_assoc x t he α).trans hx, sq.lift_snd x t he⟩
  exact (lift_iff (r ≫ D.t)).trans ((hs r (t ≫ b)).trans (lift_iff (r ≫ D.s)).symm)

section JointMono

variable {A : Scheme.{0}}

private theorem mono_prod_lift_iff (π : X ⟶ B) (a : X ⟶ A) :
    Mono (prod.lift π a) ↔ ∀ {P : Scheme.{0}} (x y : P ⟶ X),
      x ≫ a = y ≫ a → x ≫ π = y ≫ π → x = y := by
  constructor
  · intro hm P x y ha hπ
    apply (cancel_mono (prod.lift π a)).mp
    rw [prod.comp_lift, prod.comp_lift, ha, hπ]
  · intro sep
    constructor
    intro P x y h
    apply sep
    · simpa only [Category.assoc, prod.lift_snd] using congrArg (fun l ↦ l ≫ prod.snd) h
    · simpa only [Category.assoc, prod.lift_fst] using congrArg (fun l ↦ l ≫ prod.fst) h

/-- Joint monicity on test schemes is preserved by pulling back the base coordinate. -/
theorem jointly_mono_baseChange {a : X ⟶ A} (sq : IsPullback u πF π b)
    (sep : ∀ {P : Scheme.{0}} (x y : P ⟶ X), x ≫ a = y ≫ a → x ≫ π = y ≫ π → x = y)
    {P : Scheme.{0}} (x y : P ⟶ XF) (ha : x ≫ u ≫ a = y ≫ u ≫ a)
    (hπ : x ≫ πF = y ≫ πF) : x = y := by
  apply sq.hom_ext _ hπ
  apply sep
  · simpa only [Category.assoc] using ha
  · simpa only [Category.assoc, sq.w] using congrArg (fun l ↦ l ≫ b) hπ

/-- Product formulation of joint monicity after base change. -/
theorem mono_prod_lift_baseChange (a : X ⟶ A) (sq : IsPullback u πF π b)
    [Mono (prod.lift π a)] : Mono (prod.lift πF (u ≫ a)) := by
  apply (mono_prod_lift_iff _ _).mpr
  exact jointly_mono_baseChange sq ((mono_prod_lift_iff π a).mp inferInstance)

/-- A closed immersion into the relative product determines a monic pair of coordinates. -/
theorem mono_prod_lift_of_relative_closed {a : X ⟶ A} {c : B ⟶ S} {p : A ⟶ S}
    (e : π ≫ c = a ≫ p) [IsClosedImmersion (pullback.lift π a e)] : Mono (prod.lift π a) := by
  apply (mono_prod_lift_iff _ _).mpr
  intro P x y ha hπ
  apply (cancel_mono (pullback.lift π a e)).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullback.lift_fst] using hπ
  · simpa only [Category.assoc, pullback.lift_snd] using ha

end JointMono

/-- A saturated node with jointly monic coordinates carries an action after any base change. -/
theorem atlasAction_baseChange_of_saturated [GroupoidLaws D] (sq : IsPullback u πF π b)
    (hs : NodeSaturated D α π) [Mono (prod.lift π α)] : Nonempty (AtlasAction D (u ≫ α) πF) :=
  atlasAction_of_saturated D (u ≫ α) πF
    ((mono_prod_lift_iff _ _).mp (mono_prod_lift_baseChange α sq)) (hs.baseChange sq)

/-- For a saturated closed node, the relative immersion supplies joint monicity. -/
theorem atlasAction_baseChange_of_closed [GroupoidLaws D] {c : B ⟶ S}
    (sq : IsPullback u πF π b) (e : π ≫ c = α ≫ D.p)
    [IsClosedImmersion (pullback.lift π α e)] (hs : NodeSaturated D α π) :
    Nonempty (AtlasAction D (u ≫ α) πF) := by
  have : Mono (prod.lift π α) := mono_prod_lift_of_relative_closed e
  exact atlasAction_baseChange_of_saturated sq hs

#print axioms NodeSaturated.baseChange
#print axioms jointly_mono_baseChange
#print axioms mono_prod_lift_baseChange
#print axioms mono_prod_lift_of_relative_closed
#print axioms atlasAction_baseChange_of_saturated
#print axioms atlasAction_baseChange_of_closed

end Positive.Whole
