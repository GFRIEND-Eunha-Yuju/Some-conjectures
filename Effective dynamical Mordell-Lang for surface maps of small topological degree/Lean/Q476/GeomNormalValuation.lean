import Mathlib
import Q476.ConeDrop

/-!
# Q476. Valuation rings at curves on a normal affine surface

Two successive proper quotient maps would give a transcendence degree
strictly between one and two. The resulting height bound and integral
closedness give the valuation criterion after localization.
-/

namespace Q476.GeomNormalValuation

universe u

/-- A prime with a one-dimensional quotient on an affine surface has height one. -/
theorem height_eq_one (L : Type u) {A : Type u} [Field L] [CommRing A] [IsDomain A]
    [Algebra L A] [Algebra.FiniteType L A] (p : Ideal A) [p.IsPrime]
    (ht : Algebra.trdeg L A = 2) (hp : Algebra.trdeg L (A ⧸ p) = 1) :
    p.height = 1 := by
  have hne : p ≠ ⊥ := by
    intro hzero
    have inj : Function.Injective (Ideal.Quotient.mkₐ L p) := by
      apply (injective_iff_map_eq_zero (Ideal.Quotient.mkₐ L p)).mpr
      intro x hx
      have hx' : x ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rwa [hzero, Ideal.mem_bot] at hx'
    have impossible : ((1 : ℕ) : Cardinal.{u}) + 1 ≤ ((1 : ℕ) : Cardinal.{u}) := by
      simpa only [ht, hp, Nat.cast_one, one_add_one_eq_two] using
        trdeg_le_of_injective (Ideal.Quotient.mkₐ L p) inj
    exact (not_le_of_gt (Cardinal.lt_natCast_add_one_iff.mpr le_rfl)) impossible
  have upper : p.height ≤ ↑(1 : ℕ) := by
    apply Ideal.height_le_iff.mpr
    intro q hq hqp
    letI : q.IsPrime := hq
    by_cases hzero : q = ⊥
    · simp [hzero]
    have drop : Algebra.trdeg L (A ⧸ q) < Algebra.trdeg L A := by
      refine Algo.trdeg_drop_of_surjective (Ideal.Quotient.mkₐ L q)
        (Ideal.Quotient.mkₐ_surjective L q) ?_
      intro inj
      obtain ⟨x, hx, hnezero⟩ := q.ne_bot_iff.mp hzero
      apply hnezero
      apply inj
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have bound : Algebra.trdeg L (A ⧸ q) ≤ ↑(1 : ℕ) := by
      apply Cardinal.lt_natCast_add_one_iff.mp
      simpa only [ht, Nat.cast_one, one_add_one_eq_two] using drop
    have strict : Algebra.trdeg L (A ⧸ p) < Algebra.trdeg L (A ⧸ q) := by
      refine Algo.trdeg_drop_of_surjective (Ideal.Quotient.factorₐ L hqp.le)
        (Ideal.Quotient.factor_surjective hqp.le) ?_
      intro inj
      apply not_le_of_gt hqp
      intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply inj
      rw [map_zero, Ideal.Quotient.factorₐ_apply_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [hp] at strict
    exact False.elim ((not_le_of_gt strict) (by simpa using bound))
  apply le_antisymm (by simpa using upper)
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)

/-- In a normal Noetherian domain, the localization at a prime of height
at most one is a valuation ring. This also covers the zero prime. -/
theorem valuation_of_height_le_one {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (p : Ideal A) [p.IsPrime]
    (h : p.height ≤ 1) : ValuationRing (Localization.AtPrime p) := by
  have dim : Ring.KrullDimLE 1 (Localization.AtPrime p) := by
    apply Ring.krullDimLE_iff.mpr
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    simpa using (WithBot.coe_le_coe.mpr h : (↑p.height : WithBot ℕ∞) ≤ ↑(1 : ℕ∞))
  have normal : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization _ p.primeCompl (Ideal.primeCompl_le_nonZeroDivisors p)
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Localization.AtPrime p)).out 4 2).mp
  refine ⟨normal, ?_⟩
  intro P hP prime
  exact IsLocalRing.eq_maximalIdeal (prime.isMaximal_of_ne_bot hP)

/-- The valuation-ring hypothesis in the restriction-degree estimate. -/
theorem valuation_atPrime (L : Type u) {A : Type u} [Field L] [CommRing A] [IsDomain A]
    [Algebra L A] [Algebra.FiniteType L A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (p : Ideal A) [p.IsPrime]
    (ht : Algebra.trdeg L A = 2) (hp : Algebra.trdeg L (A ⧸ p) = 1) :
    ValuationRing (Localization.AtPrime p) :=
  valuation_of_height_le_one p (height_eq_one L p ht hp).le

end Q476.GeomNormalValuation
