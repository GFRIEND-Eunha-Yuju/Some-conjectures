import Q474.Geometry.StratumEquation
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Integral

/-! The pure-time branch admits a single integral polynomial witness.
A nonzero constant coefficient bounds every positive integral root. -/

open Polynomial

namespace Q474.Geometry

variable {K F α κ : Type} [Field K] [Field F] [Algebra K F] [Fintype α] [Fintype κ]

theorem algebraic_of_time_sum {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (c : ι → K) (hc : ∀ i ∈ s, c i ≠ 0) (a : ι → ℤ) (ha : Set.InjOn a (s : Set ι))
    (x : F) (hx : x ≠ 0)
    (he : (∑ i ∈ s, algebraMap K F (c i) * x ^ a i) = 0) : IsAlgebraic K x := by
  classical
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image a hs
  let b := fun j => (a j - a i).toNat
  let p : K[X] := ∑ j ∈ s, monomial (b j) (c j)
  have hc0 : p.coeff 0 = c i := by
    unfold p
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i hi]
    · simp [coeff_monomial, b]
    · intro j hj hji
      have hlt : a i < a j := lt_of_le_of_ne (hmin _ hj) (fun h => hji (ha hj hi h.symm))
      have hn : b j ≠ 0 := by unfold b; omega
      simp [coeff_monomial, hn, Ne.symm hn]
  refine ⟨p, ?_, ?_⟩
  · intro h
    rw [h, coeff_zero] at hc0
    exact hc _ hi hc0.symm
  · apply mul_right_cancel₀ (zpow_ne_zero (a i) hx)
    rw [zero_mul, ← he]
    unfold p
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hn : (b j : ℤ) = a j - a i := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin j hj))
    rw [aeval_monomial, mul_assoc, ← zpow_natCast, ← zpow_add₀ hx, hn, sub_add_cancel]

theorem pure_time_integer_relation [NumberField K] (x : Option α → F) (hx : ∀ i, x i ≠ 0)
    (hi : genericEquations K x ≠ ⊥)
    (e : minimalDifferenceLattice (genericEquations K x) ≃ₗ[ℤ] (κ → ℤ))
    (ht : ∀ j i, (e.symm (Pi.basisFun ℤ κ j)).val (some i) = 0) :
    ∃ p : ℤ[X], p.coeff 0 ≠ 0 ∧ aeval (x none) p = 0 := by
  obtain ⟨p, hp⟩ := minimal_equation_exists _ hi
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hp.2.1 (Finsupp.support_eq_empty.mp h))
  have hinj : Set.InjOn (fun u : Option α → ℤ => u none) p.support := by
    intro u hu v hv h
    funext i
    cases i with
    | none => exact h
    | some i => exact pure_time_support e ht hp hu hv i
  have ha : IsAlgebraic K (x none) := by
    apply algebraic_of_time_sum p.support hne p (fun _ h => Finsupp.mem_support_iff.mp h)
      _ hinj _ (hx none)
    have hz := hp.1
    rw [genericEquations, LinearMap.mem_ker] at hz
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] at hz
    obtain ⟨v, hv⟩ := hne
    apply mul_right_cancel₀ (show (∏ i, x (some i) ^ v (some i)) ≠ 0 from
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx _))
    rw [zero_mul, ← hz, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro u hu
    rw [Fintype.prod_option, mul_assoc]
    simp only [pure_time_support e ht hp hu hv]
  have : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  have hq : IsAlgebraic ℚ (x none) := ha.restrictScalars ℚ
  have hz := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr hq
  exact hz.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero (hx none))

theorem time_coefficient_bound (p : ℤ[X]) (hp : p.coeff 0 ≠ 0)
    (m : ℕ) (hm : p.IsRoot (m : ℤ)) : m ≤ (p.coeff 0).natAbs := by
  have hd : (m : ℤ) ∣ p.coeff 0 := by
    have h := map_dvd (constantCoeff : ℤ[X] →+* ℤ) (dvd_iff_isRoot.mpr hm)
    simpa using h
  have hnat : m ∣ (p.coeff 0).natAbs := by
    obtain ⟨b, hb⟩ := hd
    exact ⟨b.natAbs, by rw [hb, Int.natAbs_mul, Int.natAbs_natCast]⟩
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hp) hnat

end Q474.Geometry
