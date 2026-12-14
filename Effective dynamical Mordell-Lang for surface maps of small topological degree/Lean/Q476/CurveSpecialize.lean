import Q476.CurvePointEval
import Q476.CurvePlaceProjection
import Q476.CurveDifferenceConstant
import Q476.CurveDifferenceFinite

namespace Q476.CurveSpecialize

open AlgebraicCurve AlgebraicCurve.SemilinearAut WeierstrassCurve
open Q476.CurveDifferenceConstant

/-- Two finite addition formulas determine the values at both exceptional places. -/
theorem fill_exceptions {I G : Type*} [AddCommGroup G] (e : I → G) (f : I → I)
    (O : I) (T : G) (he : Function.Injective e) (hf : Function.Injective f)
    (origin : e O = 0) (moves : f O ≠ O)
    (forward : ∀ v, e v ≠ 0 → e v ≠ -T → e (f v) = e v + T)
    (backward : ∀ v, e (f v) ≠ 0 → e (f v) ≠ T → e v = e (f v) + -T)
    (v : I) : e (f v) = e v + T := by
  have atOrigin : e (f O) = T := by
    by_contra h
    have nz : e (f O) ≠ 0 := fun h0 => moves (he (h0.trans origin.symm))
    have eq := backward O nz h
    apply h
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg, ← eq, origin]
  by_cases hv : e v = 0
  · have eq := he (hv.trans origin.symm)
    rw [eq, origin, zero_add, atOrigin]
  by_cases ht : e v = -T
  · by_cases hz : e (f v) = 0
    · rw [hz, ht, neg_add_cancel]
    have ne : e (f v) ≠ T := by
      intro same
      exact hv ((congrArg e (hf (he (same.trans atOrigin.symm)))).trans origin)
    rw [backward v hz ne]
    abel
  · exact forward v hv ht

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Finite specialization determines both coordinates, in both directions. -/
def Reads (W : Affine K) (v : Place K F) (x y : F) (A : W.Point) : Prop :=
  ∀ (a b : K) (h : W.Nonsingular a b), A = .some a b h ↔ v.HasValue x a ∧ v.HasValue y b

section Evaluation

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

theorem reads_eval (D : CurvePointEval.Model K F) (v : Place K F) :
    Reads D.W v D.x D.y (D.eval v) := by
  intro a b h
  by_cases hv : v = D.O
  · subst v
    rw [D.eval_origin]
    constructor
    · intro e
      cases e
    · rintro ⟨hx, _⟩
      have bad := D.O.ord_nonneg_of_mem hx.mem
      rw [D.ox] at bad
      norm_num at bad
  obtain ⟨c, d, hcd, e, hx, hy⟩ := D.eval_finite v hv
  rw [e]
  constructor
  · intro eq
    obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj eq
    exact ⟨hx, hy⟩
  · rintro ⟨hx', hy'⟩
    obtain rfl := hx.unique hx'
    obtain rfl := hy.unique hy'
    rfl

theorem reads_apply (D : CurvePointEval.Model K F) (σ : F ≃ₐ[K] F) (v : Place K F) :
    Reads D.W v (σ D.x) (σ D.y) (D.eval ((ofAlgAut σ)⁻¹ • v)) := by
  intro a b h
  rw [reads_eval D ((ofAlgAut σ)⁻¹ • v) a b h]
  simp only [← CurvePlaceProjection.eval_some_iff, CurvePlaceProjection.eval_pullback]

end Evaluation

theorem finite_sub [DecidableEq K] [DecidableEq F] {W : Affine K}
    {x y z w : F} {hp : (W.baseChange F).toAffine.Nonsingular x y}
    {hq : (W.baseChange F).toAffine.Nonsingular z w}
    {A B T : W.Point} {v : Place K F}
    (hx : ∀ c : K, x ≠ algebraMap K F c) (ha : Reads W v x y A) (hb : Reads W v z w B)
    (sub : Affine.Point.some z w hq = Affine.Point.some x y hp - liftPoint W F T)
    (finite : A ≠ 0) (avoid : A ≠ T) : B = A - T := by
  cases A with
  | zero => exact (finite rfl).elim
  | some a b hab =>
    obtain ⟨vx, vy⟩ := (ha a b hab).mp rfl
    cases T with
    | zero =>
      change Affine.Point.some z w hq = Affine.Point.some x y hp - (0 : (W.baseChange F).toAffine.Point) at sub
      rw [sub_zero, Affine.Point.some.injEq] at sub
      change B = Affine.Point.some a b hab - (0 : W.Point)
      rw [sub_zero]
      apply (hb a b hab).mpr
      rw [sub.1, sub.2]
      exact ⟨vx, vy⟩
    | some s t hst =>
      simp only [ne_eq, Affine.Point.some.injEq] at avoid
      have sep : s ≠ a ∨ t ≠ b := by
        by_contra! same
        exact avoid ⟨same.1.symm, same.2.symm⟩
      have nonvertical : ¬(a = s ∧ b = W.negY s (W.negY s t)) := by
        rw [Affine.negY_negY]
        exact avoid
      have liftEq := (lift_nonsingular W F hst).1
      have xval := CurveDifferenceFinite.xDiff_hasValue W liftEq hp.1 (hx s).symm
        (v.hasValue_algebraMap s) (v.hasValue_algebraMap t) vx vy sep
      have yval := CurveDifferenceFinite.yDiff_hasValue W liftEq hp.1 (hx s).symm
        (v.hasValue_algebraMap s) (v.hasValue_algebraMap t) vx vy sep
      rw [liftPoint_some, sub_eq_add_neg, Affine.Point.neg_some,
        Affine.Point.add_of_X_ne (hx s), Affine.Point.some.injEq] at sub
      rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_some nonvertical]
      apply (hb _ _ _).mpr
      rw [sub.1, sub.2]
      exact ⟨xval, yval⟩

theorem finite_add [DecidableEq K] [DecidableEq F] {W : Affine K}
    {x y z w : F} {hp : (W.baseChange F).toAffine.Nonsingular x y}
    {hq : (W.baseChange F).toAffine.Nonsingular z w}
    {A B T : W.Point} {v : Place K F}
    (hx : ∀ c : K, x ≠ algebraMap K F c) (ha : Reads W v x y A) (hb : Reads W v z w B)
    (add : Affine.Point.some z w hq = Affine.Point.some x y hp + liftPoint W F T)
    (finite : A ≠ 0) (avoid : A ≠ -T) : B = A + T := by
  rw [← sub_neg_eq_add]
  exact finite_sub hx ha hb (hp := hp) (hq := hq)
    (by rw [liftPoint_neg, sub_neg_eq_add, add]) finite avoid

/-- Specialization of a translation of the generic point at all places.
The action on places is inverse to pullback on the function field. -/
theorem specialize [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [DecidableEq K] [DecidableEq F] (D : CurvePointEval.Model K F) (σ : F ≃ₐ[K] F)
    (hp : (D.W.baseChange F).toAffine.Nonsingular D.x D.y)
    (hq : (D.W.baseChange F).toAffine.Nonsingular (σ D.x) (σ D.y))
    (T : D.W.Point)
    (add : Affine.Point.some (σ D.x) (σ D.y) hq = Affine.Point.some D.x D.y hp + liftPoint D.W F T)
    (injective : Function.Injective D.eval) (moves : (ofAlgAut σ)⁻¹ • D.O ≠ D.O)
    (v : Place K F) : D.eval ((ofAlgAut σ)⁻¹ • v) = D.eval v + T := by
  have hx (c : K) : D.x ≠ algebraMap K F c := by
    intro hc
    have mem : D.x ∈ D.O.toValuationSubring := by
      rw [hc]
      exact D.O.algebraMap_mem' c
    have bad := D.O.ord_nonneg_of_mem mem
    rw [D.ox] at bad
    norm_num at bad
  have hx' (c : K) : σ D.x ≠ algebraMap K F c :=
    fun e => hx c (σ.injective (e.trans (σ.commutes c).symm))
  have reverse : Affine.Point.some D.x D.y hp =
      Affine.Point.some (σ D.x) (σ D.y) hq + liftPoint D.W F (-T) := by
    rw [liftPoint_neg, add]
    abel
  refine fill_exceptions D.eval (fun w => (ofAlgAut σ)⁻¹ • w) D.O T injective ?_
    D.eval_origin moves ?_ ?_ v
  · intro r s e
    simpa only [smul_inv_smul] using congrArg (fun z : Place K F => ofAlgAut σ • z) e
  · intro w finite avoid
    exact finite_add hx (reads_eval D w) (reads_apply D σ w) add finite avoid
  · intro w finite avoid
    exact finite_add hx' (reads_apply D σ w) (reads_eval D w) reverse finite (by simpa using avoid)

end Q476.CurveSpecialize
