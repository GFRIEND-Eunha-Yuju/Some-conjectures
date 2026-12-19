import TestVanish57Boundary

/-! Preserve a *given* defective cover along a projective refinement of any
smooth birational model. On the total spaces this uses the induced isomorphism
of global rings; no assumption on connectedness of Stein fibres is needed. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.TheoremSeven.Cone55 Positive.TheoremSix.Descent56
open private birat_etale from TestKltGeometry44SNC
open private integral_of_birat from TestBranch57Pull
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

section Rings
variable {X : ComplexVariety} (hX : X.IsNormal) (Y : BirationalModel X)

include hX in
/-- Proper birational invariance of the actual map on global sections. -/
theorem model_iso : IsIso Y.morphism.appTop := by
  have := Y.proper
  have hb : Function.Bijective Y.morphism.appTop.hom := by
    constructor
    · intro a b he
      apply X.scheme.germToFunctionField_injective ⊤
      apply (functionFieldPullback Y.morphism).injective
      rw [functionFieldPullback_germ, functionFieldPullback_germ]
      exact congrArg (Y.variety.scheme.germToFunctionField ⊤) he
    · intro b
      by_cases hb : b = 0
      · exact ⟨0, by rw [hb, map_zero]⟩
      obtain ⟨a, ha⟩ := from_base hX Y (Y.variety.scheme.germToFunctionField ⊤ b)
        (fun E _ ↦ ord_nonneg_of_section _ _ b hb E.1 trivial)
      refine ⟨a, Y.variety.scheme.germToFunctionField_injective ⊤ ?_⟩
      rw [functionFieldPullback_germ] at ha
      exact ha
  exact inferInstanceAs (IsIso (RingEquiv.ofBijective _ hb).toCommRingCatIso.hom)

/-- This is an equivalence over the same point even if `g` is neither proper
nor finite. The only proper map used is the birational modification. -/
def branch_equiv {S : Scheme.{0}} (hX : X.IsNormal) (Y : BirationalModel X)
    (g : X.scheme ⟶ S) (s : S) :
    ↥(branches (Y.morphism ≫ g) s) ≃ ↥(branches g s) := by
  have := model_iso hX Y
  let v := Spec.map Y.morphism.appTop
  have hv : IsIso v := by unfold v; infer_instance
  have he (a : Spec Γ(Y.variety.scheme, ⊤)) :
      a ∈ branches (Y.morphism ≫ g) s ↔ v a ∈ branches g s := by
    change Spec.map (Y.morphism ≫ g).appTop a = S.toSpecΓ s ↔
      Spec.map g.appTop (v a) = S.toSpecΓ s
    rw [Scheme.Hom.comp_appTop, Spec.map_comp]; rfl
  refine Equiv.ofBijective (fun a ↦ ⟨v a.val, (he _).mp a.property⟩) ⟨?_, ?_⟩
  · exact fun _ _ h ↦ Subtype.ext (v.isOpenEmbedding.injective (congrArg Subtype.val h))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := v.surjective b
    exact ⟨⟨a, (he _).mpr hb⟩, rfl⟩
end Rings

variable {X : ComplexVariety} (Y W : BirationalModel X)
    [Smooth Y.variety.structural] [Smooth W.variety.structural]
    (q : W.variety.scheme ⟶ Y.variety.scheme) [IsProjective q]
    (bq : Birat q) (eq : W.morphism = q ≫ Y.morphism)
    {A : Scheme.{0}} [IsIntegral A] [IsNoetherian A]
    (p : A ⟶ Y.variety.scheme) [IsFinite p] [Etale p]

include bq eq in
/-- Both counts are preserved, with the precise pullback map for the new cover. -/
theorem refine_cover (x : X.scheme) :
    ∃ (_ : IsIntegral (pullback q p)) (_ : IsNoetherian (pullback q p)),
      sheetDegree (pullback.fst q p) = sheetDegree p ∧
      Nat.card (branches (pullback.fst q p ≫ W.morphism) x) =
        Nat.card (branches (p ≫ Y.morphism) x) := by
  let j := pullback.fst q p
  let m := pullback.snd q p
  have cm : j ≫ q = m ≫ p := pullback.condition
  have bm : Birat m := birat_etale q bq p
  have : IsProjective m := inferInstance
  have := IsProjective.isProper m
  have sm : Smooth (m ≫ p ≫ Y.variety.structural) := by
    rw [← Category.assoc, ← cm, Category.assoc, ← Y.over_base, ← Category.assoc q,
      ← eq, W.over_base]
    infer_instance
  have ib := integral_of_birat m bm (m ≫ p ≫ Y.variety.structural)
  have nb : IsNoetherian (pullback q p) := by
    have : IsLocallyNoetherian (pullback q p) := LocallyOfFiniteType.isLocallyNoetherian m
    have : CompactSpace ↥(pullback q p) := QuasiCompact.compactSpace_of_compactSpace m
    exact {}
  have hA : (overBase (X := Y.variety) p).IsNormal := normal_of_smooth (p ≫ Y.variety.structural)
  have hB : (overBase (X := overBase (X := Y.variety) p) m).IsNormal :=
    normal_of_smooth (m ≫ p ≫ Y.variety.structural)
  have om : Scheme.BirationalOver m (𝟙 A) := by
    obtain ⟨U, i, oi, di, omi, dmi⟩ := bm
    exact (i.birationalOver m _ rfl).symm.trans ((i ≫ m).birationalOver _ _ (Category.comp_id _))
  let V := makeModel hB m om rfl (X := overBase (X := Y.variety) p)
  refine ⟨ib, nb, ?_, ?_⟩
  · let w := genericPoint W.variety.scheme
    rw [sheetDegree_eq_finrank _ w, sheetDegree_eq_finrank p (q w)]
    exact Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback q p).flip w
  · change Nat.card (branches (j ≫ W.morphism) x) = _
    rw [eq, ← Category.assoc, cm, Category.assoc]
    exact Nat.card_congr (branch_equiv hA V (p ≫ Y.morphism) x)

#print axioms model_iso
#print axioms branch_equiv
#print axioms refine_cover
end Q478.Vanish57
