import Q476.CurveDifferenceFormula
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental

/-! Descent of the difference of two points to the constant field. -/

namespace Q476.CurveDifferenceConstant

open AlgebraicCurve WeierstrassCurve Polynomial

variable {K : Type*} [Field K] (W : Affine K)

section Lift
variable (F : Type*) [Field F] [Algebra K F]

theorem lift_nonsingular {x y : K} (h : W.Nonsingular x y) :
    (W.baseChange F).toAffine.Nonsingular (algebraMap K F x) (algebraMap K F y) :=
  (W.map_nonsingular (algebraMap K F).injective x y).mpr h

/-- Extend both affine coordinates, keeping the point at infinity. -/
def liftPoint : W.Point → (W.baseChange F).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (algebraMap K F x) (algebraMap K F y)
      (lift_nonsingular W F h)

@[simp] theorem liftPoint_zero : liftPoint W F 0 = 0 := rfl

@[simp] theorem liftPoint_some {x y : K} (h : W.Nonsingular x y) :
    liftPoint W F (.some x y h) = .some (algebraMap K F x) (algebraMap K F y)
      (lift_nonsingular W F h) := rfl

@[simp] theorem liftPoint_neg (T : W.Point) :
    liftPoint W F (-T) = -(liftPoint W F T) := by
  cases T with
  | zero => rfl
  | some x y h =>
    rw [Affine.Point.neg_some, liftPoint_some, liftPoint_some, Affine.Point.neg_some,
      Affine.Point.some.injEq]
    exact ⟨rfl, (Affine.map_negY (W' := W) (algebraMap K F) x y).symm⟩

end Lift

variable {F : Type*} [Field F] [Algebra K F] [IsAlgClosed K]

/-- For a fixed constant abscissa the ordinate satisfies a monic
quadratic over the constants, in arbitrary characteristic. -/
theorem ordinate_constant (a : K) {y : F}
    (h : (W.baseChange F).toAffine.Equation (algebraMap K F a) y) :
    ∃ b : K, algebraMap K F b = y := by
  have hi : IsIntegral K y := by
    refine ⟨W.polynomial.map (evalRingHom a),
      Monic.map _ (Affine.monic_polynomial (W := W)), ?_⟩
    change (W.polynomial.map (evalRingHom a)).eval₂ (algebraMap K F) y = 0
    rw [eval₂_map]
    rw [Affine.equation_iff] at h
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_C, RingHom.comp_apply, coe_evalRingHom,
      eval_X, eval_C, map_add, map_mul, map_pow]
    linear_combination h
  have hm : y ∈ algebraicClosure K F := mem_algebraicClosure_iff.mpr hi.isAlgebraic
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hm
  exact IntermediateField.mem_bot.mp hm

variable [IsCurveOver K F] [Algebra.EssFiniteType K F]

theorem regular_constant {x : F} (regular : ∀ v : Place K F, 0 ≤ v.ord x) :
    ∃ a : K, algebraMap K F a = x := by
  obtain ⟨t, ht, hfin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have hC := constantsAreBase_of_isAlgClosed_of_transcendental t ht
  have hm : x ∈ LSpace (0 : Divisor K F) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)
    simpa only [Finsupp.zero_apply, neg_zero] using regular v
  rw [show LSpace (0 : Divisor K F) = LinearMap.range (Algebra.linearMap K F) from hC] at hm
  exact hm

theorem point_constant (R : (W.baseChange F).toAffine.Point)
    (regular : ∀ x y (h : (W.baseChange F).toAffine.Nonsingular x y),
      R = .some x y h → ∀ v : Place K F, 0 ≤ v.ord x) :
    ∃ T : W.Point, R = liftPoint W F T := by
  cases R with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    obtain ⟨a, rfl⟩ := regular_constant (regular x y h rfl)
    obtain ⟨b, rfl⟩ := ordinate_constant W a h.1
    exact ⟨.some a b ((W.map_nonsingular (algebraMap K F).injective a b).mp h), rfl⟩

variable [DecidableEq F]

theorem exists_translation (P Q : (W.baseChange F).toAffine.Point)
    (regular : ∀ x y (h : (W.baseChange F).toAffine.Nonsingular x y),
      Q - P = .some x y h → ∀ v : Place K F, 0 ≤ v.ord x) :
    ∃ T : W.Point, Q = P + liftPoint W F T := by
  obtain ⟨T, hT⟩ := point_constant W (Q - P) regular
  exact ⟨T, by rw [add_comm]; exact sub_eq_iff_eq_add.mp hT⟩

theorem exists_translation_of_xDiff {xP yP xQ yQ : F}
    (hP : (W.baseChange F).toAffine.Nonsingular xP yP)
    (hQ : (W.baseChange F).toAffine.Nonsingular xQ yQ)
    (hne : xP ≠ xQ)
    (regular : ∀ v : Place K F, 0 ≤ v.ord
      (CurveDifferenceFormula.xDiff (W.baseChange F).toAffine xP yP xQ yQ)) :
    ∃ T : W.Point, Affine.Point.some _ _ hQ =
      Affine.Point.some _ _ hP + liftPoint W F T := by
  apply exists_translation W
  intro x y h eq v
  rw [← CurveDifferenceFormula.xDiff_eq_of_sub_some hne eq]
  exact regular v

end Q476.CurveDifferenceConstant
