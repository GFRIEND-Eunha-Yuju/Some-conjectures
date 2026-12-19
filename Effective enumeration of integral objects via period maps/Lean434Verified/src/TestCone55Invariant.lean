import TestCone55Change

/-! # The discrepancy is intrinsic to the prime

Changing the form changes both divisors, not their discrepancy. This is proved
for any nonzero rational three-form, not just constant multiples of a fixed one.
-/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial Seven53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 5500

variable (X : ComplexVariety) (hn : X.IsNormal)

lemma lc_smul {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    {hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)}
    (hl : IsLogCanonical X hn d ω K 0 hQ) (u : X.scheme.functionFieldˣ) :
    IsLogCanonical X hn d ((u : X.scheme.functionField) • ω) (K + principalDivisor X.scheme u)
      0 (change_qcartier X u hQ) := by
  refine ⟨change_form X hl.1 u,hl.2.1,fun Y ↦ ?_⟩
  obtain ⟨KY,hy,h⟩ := hl.2.2 Y
  obtain ⟨KY',hy',he⟩ := change_model X u Y hn hQ hy
  exact ⟨KY',hy',fun E ↦ (h E).trans_eq (he E).symm⟩

variable (p : X.scheme ⟶ Sp D) [IsIso p] (e : p ≫ πX = X.structural)
    {ω : RationalTopForms X 3} {K : WeilDivisor X.scheme} (hK : IsDivisorOfForm X 3 ω K)
    (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))

include e in
theorem lc_every_form (hω : ω ≠ 0) : ∃ K : WeilDivisor X.scheme,
    ∃ hQ : IsQCartier X.scheme (rationalize X.scheme K + 0), IsLogCanonical X hn 3 ω K 0 hQ := by
  obtain ⟨u,rfl⟩ := form_ratio X p hn e ω hω
  obtain ⟨L,hL,hl⟩ := exists_lc X p hn e
  exact ⟨_,_,lc_smul X hn hl u⟩

include e hK in
theorem discrepancy_invariant (Y : BirationalModel X) {KY : WeilDivisor Y.variety.scheme}
    (hy : IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY)
    (E : PrimeDivisor Y.variety.scheme) :
    letI := Y.proper
    (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E =
      (normalSquareOrder (Y.morphism ≫ p) (birational_comp _ _ (model_birational Y))
        (normal_model Y.normal) E.1 E.2 : ℚ) / 2 := by
  obtain ⟨u,rfl⟩ := form_ratio X p hn e ω hK.1
  obtain ⟨L,hL,hl⟩ := exists_lc X p hn e
  have hk := divisor_unique X hn hK (change_form X hl.1 u)
  subst K
  obtain ⟨LY,hly⟩ := model_divisor X p hn e Y
  obtain ⟨L',hl',he⟩ := change_model X u Y hn hL hly
  rw [divisor_unique Y.variety Y.normal hy hl']
  exact (he E).trans (discrepancy_eq X p hn e hl.1 Y hL hly E)

include e hK in
theorem lc_of_divisor : IsLogCanonical X hn 3 ω K 0 hQ := by
  obtain ⟨K',hQ',hl⟩ := lc_every_form X hn p e hK.1
  have he := divisor_unique X hn hK hl.1
  subst K
  exact hl
