import TestCone55Final

/-! # Intrinsic non-klt locus: no form, divisor or choice of model prescribed

The strict comparison uses the same independent divisor and pullback as OAI lc.
The upper bound on the strict locus is witnessed on the smooth resolution;
for the converse we use all normal models and uniqueness of canonical divisors.
-/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial Seven53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 6500

section General
variable (X : ComplexVariety) (p : X.scheme ⟶ Sp D) [IsIso p]
    (hn : X.IsNormal) (e : p ≫ πX = X.structural)

include e in
/-- The very same prime attaining the lower bound, for all top forms,
transported along any of the complex base change isomorphisms. -/
theorem smooth_prime :
    ∃ (Y : BirationalModel X) (E : PrimeDivisor Y.variety.scheme),
      Smooth Y.variety.structural ∧ Y.morphism E.1 = inv p (Index.f Exceptional.η) ∧
      ∀ {ω : RationalTopForms X 3} {K : WeilDivisor X.scheme}, IsDivisorOfForm X 3 ω K →
        ∀ hQ : IsQCartier X.scheme (rationalize X.scheme K + 0),
          ∃ KY : WeilDivisor Y.variety.scheme,
            IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY ∧
            (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E = -1 := by
  have : IsProper Index.f := Glue.proper_blowdown
  obtain ⟨L,hL,hl⟩ := exists_lc X p hn e
  obtain ⟨Y,E,hs,hc,⟨LY,hly⟩,he⟩ := sharp X p hn e hl.1 hL (Index.f ≫ inv p)
    (birational_comp _ _ Glue.birational_blowdown)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  refine ⟨Y,E,hs,hc,?_⟩
  intro ω K hK hQ
  obtain ⟨KY,hy,_⟩ := (lc_of_divisor X hn p e hK hQ).2.2 Y
  exact ⟨KY,hy,(discrepancy_invariant X hn p e hK hQ Y hy E).trans
    ((discrepancy_eq X p hn e hl.1 Y hL hly E).symm.trans (he LY hly))⟩

include e in
/-- Even allowing an existential choice of form and testing only smooth models
with the universal compatible-divisor quantifier gives the original locus. -/
theorem intrinsic_non_klt_iff (x : X.scheme) :
    (¬ ∃ (ω : RationalTopForms X 3) (K : WeilDivisor X.scheme)
        (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
      IsDivisorOfForm X 3 ω K ∧
      ∀ Y : BirationalModel X, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier hn Y.morphism
              (rationalize X.scheme K + 0) hQ E) ↔ p x ∈ normalNonKlt := by
  constructor
  · intro h
    obtain ⟨L,hL,hl⟩ := exists_lc X p hn e
    apply (non_klt_iff X p hn e hl.1 hL x).mp
    intro ht
    apply h
    refine ⟨_,L,hL,hl.1,fun Y _ KY hy ↦ ?_⟩
    obtain ⟨LY,hly,he⟩ := ht Y
    rw [divisor_unique Y.variety Y.normal hy hly]
    exact he
  · rintro hx ⟨ω,K,hQ,hK,ht⟩
    obtain ⟨Y,E,hs,hc,he⟩ := smooth_prime X p hn e
    obtain ⟨KY,hy,heq⟩ := he hK hQ
    rw [normal_non_klt_locus.1] at hx
    have h := ((Exceptional.centre_iff _).mpr hx).map (inv p).continuous
    have hpx : inv p (p x) = x := by rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id]; rfl
    rw [hpx,← hc] at h
    exact (ne_of_gt (ht Y hs KY hy E h)) heq

include e in
/-- An actual homeomorphism of the strict-test failure subspace with the
bicanonical non-klt curve, not just a bound on the ambient dimension. -/
def nonKltHomeo :
    {x : X.scheme // ¬ ∃ (ω : RationalTopForms X 3) (K : WeilDivisor X.scheme)
        (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
      IsDivisorOfForm X 3 ω K ∧
      ∀ Y : BirationalModel X, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier hn Y.morphism
              (rationalize X.scheme K + 0) hQ E} ≃ₜ ↥normalNonKlt :=
  p.homeomorph.subtype (fun x ↦ intrinsic_non_klt_iff X p hn e x)

include e in
theorem non_klt_curve :
    topologicalKrullDim {x : X.scheme // ¬ ∃ (ω : RationalTopForms X 3) (K : WeilDivisor X.scheme)
        (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
      IsDivisorOfForm X 3 ω K ∧
      ∀ Y : BirationalModel X, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier hn Y.morphism
              (rationalize X.scheme K + 0) hQ E} = 1 :=
  (IsHomeomorph.topologicalKrullDim_eq _ (nonKltHomeo X p hn e).isHomeomorph).trans
    normal_non_klt_locus.2.2.2
end General

/-- Dimension of the independent failure locus on `(R₀ coneAtlas complexPoint).U`. -/
theorem atlas_non_klt_curve :
    topologicalKrullDim {x : atlasX // ¬ ∃ (ω : RationalTopForms atlasVariety 3)
        (K : WeilDivisor atlasVariety.scheme)
        (hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0)),
      IsDivisorOfForm atlasVariety 3 ω K ∧
      ∀ Y : BirationalModel atlasVariety, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
              (rationalize atlasVariety.scheme K + 0) hQ E} = 1 :=
  non_klt_curve atlasVariety coneIso.inv atlas_normal atlas_over.1
end Q478.TheoremSeven.Cone55
end
