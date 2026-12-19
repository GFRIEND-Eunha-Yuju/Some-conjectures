import TestCone55Sharp
import TestCone55Invariant

/-! # The lc bound, its unique centre, and failure of strictness on the actual atlas

The same smooth model and prime work simultaneously for every nonzero rational
three-form. All discrepancy tests below use the OAI pullback of Q-Cartier
Weil divisors; no comparison assumption and no new singularity predicate.
-/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial Seven53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 6500

/-- One smooth model, one exceptional prime, independent of the choice of form.
In particular the quantification over compatible canonical divisors is nonempty. -/
theorem atlas_uniform_sharp :
    ∃ (Y : BirationalModel atlasVariety) (E : PrimeDivisor Y.variety.scheme),
      Smooth Y.variety.structural ∧ Y.morphism E.1 = atlasResolution Exceptional.η ∧
      Order.coheight (Y.morphism E.1) = 2 ∧
      ∀ {ω : RationalTopForms atlasVariety 3} {K : WeilDivisor atlasVariety.scheme},
        IsDivisorOfForm atlasVariety 3 ω K →
        ∀ hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0),
          (∃ KY, IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY) ∧
          ∀ KY : WeilDivisor Y.variety.scheme,
            IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
            (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
              (rationalize atlasVariety.scheme K + 0) hQ E = -1 := by
  obtain ⟨L,hL,hl⟩ := atlas_lc
  obtain ⟨Y,E,hs,hc,⟨LY,hly⟩,he⟩ := atlas_sharp hl.1 hL
  refine ⟨Y,E,hs,hc,by rw [hc]; exact atlas_centre,?_⟩
  intro ω K hK hQ
  obtain ⟨KY,hy,_⟩ := (lc_of_divisor atlasVariety atlas_normal coneIso.inv atlas_over.1 hK hQ).2.2 Y
  refine ⟨⟨KY,hy⟩,fun D hD ↦ ?_⟩
  exact (discrepancy_invariant atlasVariety atlas_normal coneIso.inv atlas_over.1 hK hQ Y hD E).trans
    ((discrepancy_eq atlasVariety coneIso.inv atlas_normal atlas_over.1 hl.1 Y hL hly E).symm.trans
      (he LY hly))

theorem atlas_centre_specializes (x : atlasX) :
    atlasResolution Exceptional.η ⤳ x ↔ ¬ IsRegularLocalRing (atlasX.Os x) := by
  refine Iff.trans ?_ ((Exceptional.centre_iff (coneIso.inv x)).trans
    (not_congr (regular_transport coneIso.inv x)))
  constructor
  · intro h
    have hh := h.map coneIso.inv.continuous
    rwa [← Scheme.Hom.comp_apply,atlas_resolution_comp] at hh
  · intro h
    have hh := h.map coneIso.hom.continuous
    have hx : coneIso.hom (coneIso.inv x) = x := by
      rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]; rfl
    rw [hx] at hh
    exact hh

section Divisor
variable {ω : RationalTopForms atlasVariety 3} {K : WeilDivisor atlasVariety.scheme}
    (hK : IsDivisorOfForm atlasVariety 3 ω K)
    (hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0))

include hK in
/-- No prime attaining the bound on any normal proper birational model can
have a different centre. This concerns the generic point, not its specializations. -/
theorem atlas_bound_centre (Y : BirationalModel atlasVariety) {KY : WeilDivisor Y.variety.scheme}
    (hy : IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY)
    (E : PrimeDivisor Y.variety.scheme) :
    let a := (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
      (rationalize atlasVariety.scheme K + 0) hQ E;
    -1 ≤ a ∧ (a = -1 → Y.morphism E.1 = atlasResolution Exceptional.η) := by
  have := Y.proper
  obtain ⟨hl,hc⟩ := atlas_prime Y.morphism (model_birational Y) (normal_model Y.normal) E.1 E.2
  dsimp only
  rw [discrepancy_invariant atlasVariety atlas_normal coneIso.inv atlas_over.1 hK hQ Y hy E]
  unfold normalLogDiscrepancy at hl hc
  exact ⟨by linarith only [hl],fun ha ↦ hc (by linarith only [ha])⟩

include hK in
/-- The strict test using *all* OAI normal models fails exactly at the
nonregular scheme points. The reverse implication needs just one smooth model. -/
theorem atlas_non_klt_any (x : atlasX) :
    (¬ ∀ Y : BirationalModel atlasVariety, ∃ KY : WeilDivisor Y.variety.scheme,
      IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY ∧
      ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
        (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
          (rationalize atlasVariety.scheme K + 0) hQ E) ↔ ¬ IsRegularLocalRing (atlasX.Os x) := by
  constructor
  · intro h hr
    apply h
    intro Y
    obtain ⟨KY,hy,_⟩ := (lc_of_divisor atlasVariety atlas_normal coneIso.inv atlas_over.1 hK hQ).2.2 Y
    refine ⟨KY,hy,fun E hx ↦ ?_⟩
    obtain ⟨hl,hc⟩ := atlas_bound_centre hK hQ Y hy E
    refine lt_of_le_of_ne hl (fun he ↦ ?_)
    rw [hc he.symm] at hx
    exact (atlas_centre_specializes x).mp hx hr
  · intro h ht
    obtain ⟨Y,E,_,hc,_,he⟩ := atlas_uniform_sharp
    obtain ⟨KY,hy,hh⟩ := ht Y
    exact (ne_of_gt (hh E (hc.symm ▸ (atlas_centre_specializes x).mpr h))) ((he hK hQ).2 KY hy)

include hK in
/-- Even the universal test on smooth models with every compatible divisor
(upstairs) is equivalent to regularity at the point. -/
theorem atlas_smooth_strict_iff (x : atlasX) :
    (∀ Y : BirationalModel atlasVariety, Smooth Y.variety.structural →
      ∀ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
        ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
          (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
            (rationalize atlasVariety.scheme K + 0) hQ E) ↔ IsRegularLocalRing (atlasX.Os x) := by
  constructor
  · intro ht
    by_contra h
    obtain ⟨Y,E,hs,hc,_,he⟩ := atlas_uniform_sharp
    obtain ⟨⟨KY,hy⟩,hh⟩ := he hK hQ
    exact (ne_of_gt (ht Y hs KY hy E (hc.symm ▸ (atlas_centre_specializes x).mpr h))) (hh KY hy)
  · intro hr Y _ KY hy E hx
    obtain ⟨hl,hc⟩ := atlas_bound_centre hK hQ Y hy E
    refine lt_of_le_of_ne hl (fun he ↦ ?_)
    rw [hc he.symm] at hx
    exact (atlas_centre_specializes x).mp hx hr
end Divisor

/-- No choice of rational top form or canonical divisor can make the strict
inequalities hold, even if we restrict to smooth models. -/
theorem atlas_no_klt :
    ¬ ∃ (ω : RationalTopForms atlasVariety 3) (K : WeilDivisor atlasVariety.scheme)
        (hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0)),
      IsDivisorOfForm atlasVariety 3 ω K ∧
      ∀ Y : BirationalModel atlasVariety, Smooth Y.variety.structural →
        ∃ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY ∧
          ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
            pullbackQCartier atlas_normal Y.morphism (rationalize atlasVariety.scheme K + 0) hQ E := by
  rintro ⟨ω,K,hQ,hK,ht⟩
  obtain ⟨Y,E,hs,_,_,he⟩ := atlas_uniform_sharp
  obtain ⟨KY,hy,h⟩ := ht Y hs
  exact (ne_of_gt (h E)) ((he hK hQ).2 KY hy)

/-- The statement on the original atlas, with no prescribed form, divisor,
or Q-Cartier input. -/
theorem atlas_lc_not_klt_every (ω : RationalTopForms atlasVariety 3) (hω : ω ≠ 0) :
    ∃ K : WeilDivisor atlasVariety.scheme,
    ∃ hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0),
    IsLogCanonical atlasVariety atlas_normal 3 ω K 0 hQ ∧
    ¬ ∀ Y : BirationalModel atlasVariety, Smooth Y.variety.structural →
      ∃ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY ∧
        ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
          pullbackQCartier atlas_normal Y.morphism (rationalize atlasVariety.scheme K + 0) hQ E := by
  obtain ⟨K,hQ,hl⟩ := lc_every_form atlasVariety atlas_normal coneIso.inv atlas_over.1 hω
  exact ⟨K,hQ,hl,fun ht ↦ atlas_no_klt ⟨ω,K,hQ,hl.1,ht⟩⟩

end Q478.TheoremSeven.Cone55
end
