module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields
import Mathlib.Tactic.Linarith

/-! Height inequalities in a many-sorted number field model. -/

@[expose] public section
noncomputable section

namespace Q472Jac

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable {K : Fam C} [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable [M.Basic] [M.NumberFieldTheory K]

/-- The absolute logarithms scale pointwise, including at zero. -/
lemma height_pow (x : M.ty K) (n : ℕ) :
    M.height (x ^ n) = (n : M.R) * M.height x := by
  have h : |M.logAbs (x ^ n)| = n • |M.logAbs x| := by
    apply Cost.ext
    intro v
    rw [Cost.abs_apply, Cost.nsmul_apply, Cost.abs_apply, M.logAbs_apply,
      map_pow, M.log_pow, M.logAbs_apply, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : M.R) ≤ n)]
  apply mul_left_cancel₀ (two_ne_zero' M.R)
  rw [← M.mean_abs_logAbs, h, M.mean_nsmul, M.mean_abs_logAbs, mul_left_comm]

/-- Charge one unit per summand, including the first, so the bound also
applies to an empty sum. -/
lemma height_sum_le {ι : Type*} (s : Finset ι) (f : ι → M.ty K) :
    M.height (∑ i ∈ s, f i) ≤ (s.card : M.R) + ∑ i ∈ s, M.height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Finset.sum_insert hi, Nat.cast_add, Nat.cast_one]
    apply (M.height_add_le _ _).trans
    linarith only [ih, M.log_le_sub_one_of_pos zero_lt_two]

lemma mean_hit_le (x : M.ty K) :
    M.mean (M.hit x) ≤ 2 * M.height x :=
  (M.mean_mono (M.hit_le_abs_logAbs x)).trans_eq (M.mean_abs_logAbs x)

lemma minor_mean_hit_of_minor_height {H : M.R} {x : M.ty K}
    (hx : Minor H (M.height x)) : Minor H (M.mean (M.hit x)) := by
  apply (hx.add hx).of_le
  rw [← two_mul]
  exact mean_hit_le M x

end Q472Jac
