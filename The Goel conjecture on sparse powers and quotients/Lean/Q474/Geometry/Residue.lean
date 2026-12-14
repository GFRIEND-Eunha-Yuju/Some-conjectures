import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Residues of logarithmic derivatives in a one-variable rational function field. -/

namespace Q474.Geometry

open Polynomial

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- The value of a rational function regular at the origin, in parameter t. -/
def ValueAtOrigin (t x : E) (a : L) : Prop :=
  ∃ p q : L[X], q.eval 0 ≠ 0 ∧ x * aeval t q = aeval t p ∧ p.eval 0 = a * q.eval 0

namespace ValueAtOrigin

variable {t x y : E} {a b : L}

theorem unique (ht : Transcendental L t) (hx : ValueAtOrigin t x a)
    (hy : ValueAtOrigin t x b) : a = b := by
  obtain ⟨p, q, hq, hpq, hp⟩ := hx
  obtain ⟨r, s, hs, hrs, hr⟩ := hy
  have eq : p * s = r * q := by
    apply (transcendental_iff_injective.mp ht)
    rw [map_mul, map_mul, ← hpq, ← hrs]
    ring
  have e := congrArg (fun f : L[X] => f.eval 0) eq
  change (p * s).eval 0 = (r * q).eval 0 at e
  rw [eval_mul, eval_mul, hp, hr, mul_assoc, mul_assoc, mul_comm (s.eval 0)] at e
  exact mul_right_cancel₀ (mul_ne_zero hq hs) e

theorem const (t : E) (a : L) : ValueAtOrigin t (algebraMap L E a) a := by
  exact ⟨C a, 1, by simp, by simp, by simp⟩

theorem add (hx : ValueAtOrigin t x a) (hy : ValueAtOrigin t y b) :
    ValueAtOrigin t (x + y) (a + b) := by
  obtain ⟨p, q, hq, hpq, hp⟩ := hx
  obtain ⟨r, s, hs, hrs, hr⟩ := hy
  refine ⟨p * s + r * q, q * s, by rw [eval_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
  · simp only [map_add, map_mul, ← hpq, ← hrs]
    ring
  · simp only [eval_add, eval_mul, hp, hr]
    ring

theorem neg (hx : ValueAtOrigin t x a) : ValueAtOrigin t (-x) (-a) := by
  obtain ⟨p, q, hq, hpq, hp⟩ := hx
  exact ⟨-p, q, hq, by rw [neg_mul, hpq, map_neg], by rw [eval_neg, hp, neg_mul]⟩

theorem sub (hx : ValueAtOrigin t x a) (hy : ValueAtOrigin t y b) :
    ValueAtOrigin t (x - y) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem const_mul (b : L) (hx : ValueAtOrigin t x a) :
    ValueAtOrigin t (algebraMap L E b * x) (b * a) := by
  obtain ⟨p, q, hq, hpq, hp⟩ := hx
  exact ⟨C b * p, q, hq, by rw [mul_assoc, hpq, map_mul, aeval_C],
    by rw [eval_mul, eval_C, hp, mul_assoc]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E} {g : ι → L}
    (h : ∀ i, ValueAtOrigin t (f i) (g i)) :
    ValueAtOrigin t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const t (0 : L)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end ValueAtOrigin

variable {t : E} (D : Derivation L E E)

private theorem mul_dlog_mul (t : E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    t * (D (x * y) / (x * y)) = t * (D x / x) + t * (D y / y) := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem mul_dlog_div (t : E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    t * (D (x / y) / (x / y)) = t * (D x / x) - t * (D y / y) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← mul_dlog_mul D t (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem polynomial_dlog_residue (ht : Transcendental L t) (hD : D t = 1)
    (p : L[X]) (hp : p ≠ 0) :
    ValueAtOrigin t (t * (D (aeval t p) / aeval t p)) (p.natTrailingDegree : L) := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact (hp rfl).elim
  | MC p a h0 ha _ =>
    have h : (p + C a).eval 0 ≠ 0 := by
      rw [eval_add, eval_C, ← coeff_zero_eq_eval_zero, h0, zero_add]
      exact ha
    have hn : aeval t (p + C a) ≠ 0 :=
      (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hp
    have hd : (p + C a).natTrailingDegree = 0 := by
      apply natTrailingDegree_eq_zero.mpr
      exact Or.inr (by rw [coeff_zero_eq_eval_zero]; exact h)
    refine ⟨X * derivative (p + C a), p + C a, h, ?_, ?_⟩
    · rw [mul_assoc, div_mul_cancel₀ _ hn, D.map_aeval, hD, smul_eq_mul, mul_one,
          map_mul, aeval_X]
    · rw [hd, Nat.cast_zero, zero_mul, eval_mul, eval_X, zero_mul]
  | MX p hp' ih =>
    have hn : aeval t p ≠ 0 :=
      (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hp'
    have ht0 : t ≠ 0 := by
      intro e
      rw [e] at hD
      exact zero_ne_one (D.map_zero.symm.trans hD)
    have hd : (p * X).natTrailingDegree = p.natTrailingDegree + 1 := by
      simpa only [pow_one] using natTrailingDegree_mul_X_pow hp' 1
    rw [map_mul, aeval_X, mul_dlog_mul D t hn ht0, hD, mul_one_div,
        div_self ht0, hd, Nat.cast_add, Nat.cast_one]
    exact (ih hp').add (by simpa using ValueAtOrigin.const t (1 : L))

/-- The residue of dlog(p/q) is the order of vanishing of p minus that of q. -/
theorem rational_dlog_residue (ht : Transcendental L t) (hD : D t = 1)
    (p q : L[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    ValueAtOrigin t (t * (D (aeval t p / aeval t q) / (aeval t p / aeval t q)))
      (((p.natTrailingDegree : ℤ) - (q.natTrailingDegree : ℤ) : ℤ) : L) := by
  have hp' : aeval t p ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hp
  have hq' : aeval t q ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hq
  rw [mul_dlog_div D t hp' hq', Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact (polynomial_dlog_residue D ht hD p hp).sub (polynomial_dlog_residue D ht hD q hq)

theorem exists_dlog_residue (ht : Transcendental L t) (hD : D t = 1)
    (y : E) (hy : y ≠ 0) (hm : y ∈ IntermediateField.adjoin L {t}) :
    ∃ v : ℤ, ValueAtOrigin t (t * (D y / y)) (v : L) := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff L y).mp hm
  have hp : p ≠ 0 := by rintro rfl; simp at hy
  have hq : q ≠ 0 := by rintro rfl; simp at hy
  exact ⟨_, rational_dlog_residue D ht hD p q hp hq⟩

theorem mul_dlog_parameter_pow (hD : D t = 1) (n : ℕ) :
    t * (D (t ^ n) / t ^ n) = (n : E) := by
  have ht0 : t ≠ 0 := by
    intro e
    rw [e] at hD
    exact zero_ne_one (D.map_zero.symm.trans hD)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_dlog_mul D t (pow_ne_zero n ht0) ht0, ih, hD,
        mul_one_div, div_self ht0, Nat.cast_succ]

variable {κ ι : Type*} [Fintype ι]

/-- Taking residues preserves a Gauss chart defined over the constant field.
The distinguished norm t^n supplies a nonzero coordinate whenever n is positive. -/
theorem gauss_chart_integral_residue [CharZero L]
    (ht : Transcendental L t) (hD : D t = 1)
    (y : κ → E) (hy : ∀ i, y i ≠ 0)
    (hm : ∀ i, y i ∈ IntermediateField.adjoin L {t})
    (i₀ : κ) (n : ℕ) (hpow : y i₀ = t ^ n)
    (a : ι → κ → L) (j : ι → κ)
    (chart : ∀ i, D (y i) / y i =
      ∑ l, algebraMap L E (a l i) * (D (y (j l)) / y (j l))) :
    ∃ v : κ → ℤ, v i₀ = (n : ℤ) ∧
      ∀ i, (v i : L) = ∑ l, a l i * (v (j l) : L) := by
  classical
  have hex := fun i => exists_dlog_residue D ht hD (y i) (hy i) (hm i)
  let v : κ → ℤ := fun i => Classical.choose (hex i)
  have hv (i : κ) : ValueAtOrigin t (t * (D (y i) / y i)) (v i : L) :=
    Classical.choose_spec (hex i)
  refine ⟨v, ?_, fun i => ?_⟩
  · apply Int.cast_injective (α := L)
    apply ValueAtOrigin.unique ht (hv i₀)
    rw [hpow, mul_dlog_parameter_pow D hD, Int.cast_natCast]
    simpa only [map_natCast] using ValueAtOrigin.const t (n : L)
  · apply ValueAtOrigin.unique ht (hv i)
    rw [chart i, Finset.mul_sum]
    apply ValueAtOrigin.sum
    intro l
    rw [mul_left_comm t]
    exact (hv (j l)).const_mul (a l i)

end Q474.Geometry
