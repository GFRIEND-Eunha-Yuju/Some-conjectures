import TestDiscrepancy56Centre
import TestCone55Divisors

/-! The positive part of a rounded zero-boundary discrepancy is exceptional.
The two canonical divisors come from the actual same rational form. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Set Q478.Discrepancy56
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.TheoremSeven.Cone55 (ord_surjective)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 500000

variable {X : ComplexVariety} (hX : X.IsNormal) (Y : BirationalModel X)
    {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    {KY : WeilDivisor Y.variety.scheme}

include hX in
/-- Compare the two thresholds for regularity of scalar multiples of the form. -/
theorem canonical_at_prime (hK : IsDivisorOfForm X d ω K)
    (hY : IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY)
    (E : PrimeDivisor Y.variety.scheme) (he : Order.coheight (Y.morphism E.1) = 1) :
    KY E = K ⟨Y.morphism E.1, he⟩ := by
  let F : PrimeDivisor X.scheme := ⟨Y.morphism E.1, he⟩
  have test (m : ℤ) : 0 ≤ m + K F ↔ 0 ≤ m + KY E := by
    obtain ⟨v, hv⟩ := ord_surjective X hX F m
    let w := Units.map Y.fieldEquiv.toRingEquiv.toRingHom.toMonoidHom v
    have hw : Y.variety.scheme.ord (w : Y.variety.scheme.functionField) E.1 = m := by
      change Y.variety.scheme.ord (Y.fieldEquiv.toRingEquiv.toRingHom v) E.1 = m
      rw [Y.induced, ord_centre hX Y E.1 he _ v.ne_zero]
      exact hv
    rw [← hv, ← hK.2 F v]
    have h := regular_centre hX Y E.1 he d ((v : X.scheme.functionField) • ω)
    have hs : fieldPullback Y.fieldEquiv d ((v : X.scheme.functionField) • ω) =
        (w : Y.variety.scheme.functionField) • fieldPullback Y.fieldEquiv d ω :=
      act_smul d Y.fieldEquiv.toAlgHom v ω
    rw [hs, hY.2 E w, hw] at h
    rw [hv]
    exact h
  have a := test (-K F)
  have b := test (-KY E)
  change KY E = K F
  omega

/-- The same statement for Q-Cartier pullback, with no index-one hypothesis. -/
theorem pullback_at_prime (D : RationalWeilDivisor X.scheme) (hD : IsQCartier X.scheme D)
    (E : PrimeDivisor Y.variety.scheme) (he : Order.coheight (Y.morphism E.1) = 1) :
    pullbackQCartier hX Y.morphism D hD E = D ⟨Y.morphism E.1, he⟩ := by
  obtain ⟨n, hn, h⟩ := hD
  obtain ⟨U, hu, v, hv⟩ := h (Y.morphism E.1)
  rw [pullbackQCartier_apply_of_local hX Y.morphism D _ n hn U v hv E hu,
    ord_centre hX Y E.1 he _ v.ne_zero, ← hv ⟨Y.morphism E.1, he⟩ hu]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

theorem discrepancy_at_prime (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (hK : IsDivisorOfForm X d ω K)
    (hY : IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY)
    (E : PrimeDivisor Y.variety.scheme) (he : Order.coheight (Y.morphism E.1) = 1) :
    discrepancy hX K hQ Y KY E = 0 := by
  rw [discrepancy, Finsupp.sub_apply, pullback_at_prime hX Y _ _ E he, add_zero]
  change (KY E : ℚ) - (K ⟨Y.morphism E.1, he⟩ : ℚ) = 0
  rw [canonical_at_prime hX Y hK hY E he, sub_self]

/-- For nonnegative parameters a positive coefficient cannot lie over a prime on X. -/
theorem rounded_at_prime (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (hK : IsDivisorOfForm X d ω K)
    (hY : IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY)
    {x : X.scheme} {M : WeilDivisor Y.variety.scheme}
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) {t : ℚ} (ht : 0 ≤ t)
    (E : PrimeDivisor Y.variety.scheme) (he : Order.coheight (Y.morphism E.1) = 1) :
    rounded (discrepancy hX K hQ Y KY) M t E ≤ 0 := by
  obtain ⟨s, hs, _, h⟩ := (hm E).1
  have hm0 : 0 ≤ M E := h ▸ ord_nonneg_of_section Y.variety.scheme ⊤ _
    (pull_nonzero Y.morphism s hs) E.1 trivial
  rw [rounded_apply, discrepancy_at_prime hX Y hQ hK hY E he, Int.ceil_le, Int.cast_zero]
  exact sub_nonpos.mpr (mul_nonneg ht (by exact_mod_cast hm0))

#print axioms canonical_at_prime
#print axioms pullback_at_prime
#print axioms discrepancy_at_prime
#print axioms rounded_at_prime
end Q478.Vanish57
