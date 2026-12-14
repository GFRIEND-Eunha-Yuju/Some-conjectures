import Q474.Decision.LowDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Fixed-length power coordinates of a simple algebraic extension. -/
namespace Q474.Decision.FieldCode

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Division by the minimal polynomial gives a list of exactly the prescribed
length, including all terminal zeros. -/
theorem exists_horner_coordinates_of_mem (a : K) (ha : IsIntegral ℚ a) (x : K)
    (hx : x ∈ IntermediateField.adjoin ℚ ({a} : Set K)) :
    ∃ l : List ℚ, l.length = (minpoly ℚ a).natDegree ∧
      x = Q474.Decision.horner a (l.map (fun c : ℚ => (c : K))) := by
  change x ∈ (IntermediateField.adjoin ℚ ({a} : Set K)).toSubalgebra at hx
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
  obtain ⟨p, hp⟩ := hx
  have hdeg := degree_modByMonic_lt p (minpoly.monic ha)
  have hcoeff : ∀ j, (minpoly ℚ a).natDegree ≤ j →
      (p %ₘ minpoly ℚ a).coeff j = 0 := by
    intro j hj
    exact coeff_eq_zero_of_degree_lt (hdeg.trans_le
      (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hj)))
  refine ⟨coefficientBlock (minpoly ℚ a).natDegree (p %ₘ minpoly ℚ a).coeff,
    coefficientBlock_length _ _, ?_⟩
  rw [← aeval_coordinatePoly, coordinatePoly_block _ _ hcoeff,
    minpoly.aeval_modByMonic_minpoly]
  exact hp.symm

theorem exists_horner_coordinates (a : K) (ha : IsIntegral ℚ a)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (x : K) :
    ∃ l : List ℚ, l.length = (minpoly ℚ a).natDegree ∧
      x = Q474.Decision.horner a (l.map (fun c : ℚ => (c : K))) := by
  apply exists_horner_coordinates_of_mem a ha x
  rw [hgen]
  trivial

private theorem coordinatePoly_injective_of_length (l r : List ℚ)
    (hlen : l.length = r.length) (heq : coordinatePoly l = coordinatePoly r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons c l ih =>
    cases r with
    | nil => simp at hlen
    | cons d r =>
      rw [coordinatePoly, coordinatePoly] at heq
      have hcd : c = d := by simpa using congrArg (Polynomial.eval (0 : ℚ)) heq
      subst d
      have ht := mul_left_cancel₀ X_ne_zero (add_left_cancel heq)
      exact congrArg (List.cons c) (ih r (Nat.succ.inj hlen) ht)

/-- At a fixed length at most the degree of the minimal polynomial,
two lists representing the same element are equal, including any zero padding. -/
theorem horner_coordinates_injective (a : K) (l r : List ℚ)
    (hlen : l.length = r.length) (hdeg : l.length ≤ (minpoly ℚ a).natDegree)
    (heq : Q474.Decision.horner a (l.map (fun c : ℚ => (c : K))) =
      Q474.Decision.horner a (r.map (fun c : ℚ => (c : K)))) : l = r := by
  apply coordinatePoly_injective_of_length l r hlen
  have hz : aeval a (coordinatePoly l - coordinatePoly r) = 0 := by
    rw [map_sub, aeval_coordinatePoly, aeval_coordinatePoly, heq, sub_self]
  by_contra hne
  have hle := natDegree_le_of_dvd (minpoly.dvd ℚ a hz) (sub_ne_zero.mpr hne)
  cases l with
  | nil =>
    cases r with
    | nil => exact hne rfl
    | cons => simp at hlen
  | cons c l =>
    cases r with
    | nil => simp at hlen
    | cons d r =>
      have htail : l.length = r.length := Nat.succ.inj hlen
      have hmax := natDegree_sub_le_of_le (coordinatePoly_natDegree c l)
        (coordinatePoly_natDegree d r)
      rw [← htail, max_self] at hmax
      exact Nat.not_succ_le_self l.length (hdeg.trans (hle.trans hmax))

end Q474.Decision.FieldCode
