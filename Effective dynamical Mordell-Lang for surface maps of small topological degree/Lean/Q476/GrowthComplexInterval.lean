import Mathlib
import Q476.AlgoInterval

namespace Q476.Algo.RatInterval

def neg (a : RatInterval) : RatInterval :=
  ⟨fun n => -a.upper n, fun n => -a.lower n⟩

theorem Encloses.neg {a : RatInterval} {x : ℝ} (ha : a.Encloses x) :
    a.neg.Encloses (-x) := by
  apply Encloses.of_tendsto
  · intro n
    simp only [RatInterval.neg, Rat.cast_neg]
    exact ⟨neg_le_neg (ha.bounds n).2, neg_le_neg (ha.bounds n).1⟩
  · simpa only [RatInterval.neg, Rat.cast_neg] using ha.upper_tendsto.neg
  · simpa only [RatInterval.neg, Rat.cast_neg] using ha.lower_tendsto.neg

private def positive (a : RatInterval) : RatInterval :=
  a.maximum (constant 0)

private theorem positive_encloses {a : RatInterval} {x : ℝ} (ha : a.Encloses x) :
    a.positive.Encloses (max x 0) := by
  simpa only [positive, Rat.cast_zero] using ha.maximum (constant_encloses 0)

/-- Split arbitrary signed intervals into nonnegative parts. -/
def signedMul (a b : RatInterval) : RatInterval :=
  ((a.positive.mul b.positive).add (a.neg.positive.mul b.neg.positive)).add
    ((a.positive.mul b.neg.positive).add (a.neg.positive.mul b.positive)).neg

private theorem parts (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

private theorem positive_mul {a b : RatInterval} {x y : ℝ} (ha : a.Encloses x)
    (hb : b.Encloses y) :
    (a.positive.mul b.positive).Encloses (max x 0 * max y 0) :=
  (positive_encloses ha).mul (positive_encloses hb) (le_max_right _ _) (le_max_right _ _)

theorem Encloses.signedMul {a b : RatInterval} {x y : ℝ} (ha : a.Encloses x)
    (hb : b.Encloses y) : (a.signedMul b).Encloses (x * y) := by
  have product : x * y =
      (max x 0 * max y 0 + max (-x) 0 * max (-y) 0) +
      -(max x 0 * max (-y) 0 + max (-x) 0 * max y 0) := by
    calc
      x * y = (max x 0 - max (-x) 0) * (max y 0 - max (-y) 0) := by rw [parts, parts]
      _ = _ := by ring
  rw [product]
  exact ((positive_mul ha hb).add (positive_mul ha.neg hb.neg)).add
    ((positive_mul ha hb.neg).add (positive_mul ha.neg hb)).neg

end Q476.Algo.RatInterval

namespace Q476.Growth

open Algo Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- Coefficients in increasing order, starting with the constant term. -/
def evalList (p : List ℚ) (θ : K) : K :=
  p.foldr (fun (a : ℚ) (y : K) => (a : K) + θ * y) (0 : K)

theorem exists_evalList (q : Polynomial ℚ) (θ : K) :
    ∃ p : List ℚ, evalList p θ = aeval θ q := by
  by_cases hq : q = 0
  · subst q
    refine ⟨[], ?_⟩
    change (0 : K) = aeval θ (0 : Polynomial ℚ)
    rw [map_zero]
  · obtain ⟨p, hp⟩ := exists_evalList q.divX θ
    refine ⟨q.coeff 0 :: p, ?_⟩
    change (q.coeff 0 : K) + θ * evalList p θ = aeval θ q
    rw [hp, add_comm]
    have identity := congrArg (aeval θ) (Polynomial.X_mul_divX_add q)
    rw [map_add, map_mul, aeval_X, aeval_C] at identity
    simpa using identity
termination_by q.degree
decreasing_by exact Polynomial.degree_divX_lt hq

structure ComplexInterval where
  re : RatInterval
  im : RatInterval

namespace ComplexInterval

def Encloses (c : ComplexInterval) (z : ℂ) : Prop :=
  c.re.Encloses z.re ∧ c.im.Encloses z.im

def constant (q : ℚ) : ComplexInterval :=
  ⟨RatInterval.constant q, RatInterval.constant 0⟩

theorem constant_encloses (q : ℚ) : (constant q).Encloses (q : ℂ) := by
  have cast : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
  rw [cast]
  refine ⟨RatInterval.constant_encloses q, ?_⟩
  simpa only [constant, Rat.cast_zero, Complex.ofReal_im] using RatInterval.constant_encloses 0

def add (c d : ComplexInterval) : ComplexInterval :=
  ⟨c.re.add d.re, c.im.add d.im⟩

def mul (c d : ComplexInterval) : ComplexInterval :=
  ⟨(c.re.signedMul d.re).add (c.im.signedMul d.im).neg,
   (c.re.signedMul d.im).add (c.im.signedMul d.re)⟩

variable {c d : ComplexInterval} {z w : ℂ}

theorem Encloses.add (hc : c.Encloses z) (hd : d.Encloses w) :
    (c.add d).Encloses (z + w) :=
  ⟨hc.1.add hd.1, hc.2.add hd.2⟩

theorem Encloses.mul (hc : c.Encloses z) (hd : d.Encloses w) :
    (c.mul d).Encloses (z * w) := by
  constructor
  · rw [Complex.mul_re, sub_eq_add_neg]
    exact (hc.1.signedMul hd.1).add (hc.2.signedMul hd.2).neg
  · rw [Complex.mul_im]
    exact (hc.1.signedMul hd.2).add (hc.2.signedMul hd.1)

/- Cache the four rational endpoints at the requested precision after each step.
   Later products can reuse them without recomputing the whole suffix. -/
private def sample (a : RatInterval) (n : ℕ) : RatInterval :=
  let lower := a.lower n
  let upper := a.upper n
  ⟨fun _ => lower, fun _ => upper⟩

private def hornerAt (c : ComplexInterval) (n : ℕ) : List ℚ → ComplexInterval
  | [] => constant 0
  | q :: p =>
    let next := (constant q).add (c.mul (hornerAt c n p))
    ⟨sample next.re n, sample next.im n⟩

def horner (c : ComplexInterval) (p : List ℚ) : ComplexInterval :=
  ⟨⟨fun n => (hornerAt c n p).re.lower n, fun n => (hornerAt c n p).re.upper n⟩,
   ⟨fun n => (hornerAt c n p).im.lower n, fun n => (hornerAt c n p).im.upper n⟩⟩

theorem horner_cons (c : ComplexInterval) (q : ℚ) (p : List ℚ) :
    c.horner (q :: p) = (constant q).add (c.mul (c.horner p)) := by
  rfl

theorem horner_encloses_complex (h : c.Encloses z) (p : List ℚ) :
    (c.horner p).Encloses (p.foldr (fun (q : ℚ) (y : ℂ) => (q : ℂ) + z * y) 0) := by
  induction p with
  | nil =>
    change (constant 0).Encloses (0 : ℂ)
    simpa only [Rat.cast_zero] using constant_encloses 0
  | cons q p ih =>
    rw [horner_cons]
    exact (constant_encloses q).add (h.mul ih)

theorem horner_encloses {θ : K} (e : K →+* ℂ) (h : c.Encloses (e θ)) (p : List ℚ) :
    (c.horner p).Encloses (e (evalList p θ)) := by
  have commute : e (evalList p θ) =
      p.foldr (fun (q : ℚ) (y : ℂ) => (q : ℂ) + e θ * y) 0 := by
    induction p with
    | nil => exact map_zero e
    | cons q p ih =>
      change e ((q : K) + θ * evalList p θ) = _
      simp only [List.foldr_cons, map_add, map_mul, map_ratCast, ih]
  rw [commute]
  exact horner_encloses_complex h p

end ComplexInterval
end Q476.Growth
