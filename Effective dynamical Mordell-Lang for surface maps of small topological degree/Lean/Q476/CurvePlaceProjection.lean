import Q476.CurvePullback
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Nyll.AlgebraicCurves.Places.Evaluation.HasValueIffMemEqOrOrdSubPos

/-! Project places to the affine coordinate with its point at infinity.
For a pullback of functions, the corresponding map of places uses the
inverse action on valuation rings. -/

namespace Q476.CurvePlaceProjection

open AlgebraicCurve AlgebraicCurve.SemilinearAut

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open Classical in
noncomputable def eval (t : F) (v : Place K F) : Option K :=
  if t ∈ v.toValuationSubring then some (v.evalAt t) else none

theorem eval_none_iff (t : F) (v : Place K F) :
    eval t v = none ↔ t ∉ v.toValuationSubring := by
  classical
  by_cases h : t ∈ v.toValuationSubring <;> simp [eval, h]

theorem eval_of_value {v : Place K F} {t : F} {c : K} (h : v.HasValue t c) :
    eval t v = some c := by
  classical
  rw [eval, if_pos h.mem, v.evalAt_of_mem h.mem, h.residue_eq, v.residueInv_algebraMap]

private theorem finite_support [HasPrincipalDivisors K F] (t : F) (ht : t ≠ 0) :
    {v : Place K F | v.ord t ≠ 0}.Finite := by
  obtain ⟨D, hD, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) t ht
  refine D.support.finite_toSet.subset ?_
  intro v hv
  exact Finsupp.mem_support_iff.mpr (by rw [hD v]; exact hv)

variable [IsCurveOver K F] [IsAlgClosed K]

theorem value_of_mem {v : Place K F} {t : F} (h : t ∈ v.toValuationSubring) :
    v.HasValue t (v.evalAt t) := by
  have hv : v.IsRational :=
    v.deg_eq_one_iff_surjective_algebraMap_residueField.mp
      (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  exact ⟨h, (v.algebraMap_evalAt hv h).symm⟩

theorem eval_some_iff (t : F) (v : Place K F) (c : K) :
    eval t v = some c ↔ v.HasValue t c := by
  refine ⟨fun he => ?_, eval_of_value⟩
  by_cases h : t ∈ v.toValuationSubring
  · have hv := value_of_mem h
    have hc := Option.some.inj ((eval_of_value hv).symm.trans he)
    exact hc ▸ hv
  · rw [(eval_none_iff t v).mpr h] at he
    contradiction

theorem finite_fiber {t : F} (ht : Transcendental K t) (z : Option K) :
    {v : Place K F | eval t v = z}.Finite := by
  have hn (c : K) : t ≠ algebraMap K F c := by
    intro h
    apply ht
    rw [h]
    exact isAlgebraic_algebraMap c
  cases z with
  | none =>
    have ht0 : t ≠ 0 := by simpa only [map_zero] using hn 0
    refine (finite_support (K := K) t ht0).subset ?_
    intro v hv
    exact fun he => (eval_none_iff t v).mp hv (v.mem_of_ord_nonneg ht0 he.ge)
  | some c =>
    refine (finite_support (K := K) (t - algebraMap K F c) (sub_ne_zero.mpr (hn c))).subset ?_
    intro v hv
    have h := (v.hasValue_iff_mem_and_eq_or_ord_sub_pos t c).mp
      ((eval_some_iff t v c).mp hv)
    exact ne_of_gt (h.2.resolve_left (hn c))

theorem eval_pullback (σ : F ≃ₐ[K] F) (t : F) (v : Place K F) :
    eval t ((ofAlgAut σ)⁻¹ • v) = eval (σ t) v := by
  have hm : t ∈ ((ofAlgAut σ)⁻¹ • v).toValuationSubring ↔ σ t ∈ v.toValuationSubring := by
    constructor
    · intro h
      apply v.mem_toValuationSubring_of_ord_nonneg
      rw [CurvePullback.ord_apply]
      exact Place.ord_nonneg_of_mem _ h
    · intro h
      apply Place.mem_toValuationSubring_of_ord_nonneg
      rw [← CurvePullback.ord_apply]
      exact v.ord_nonneg_of_mem h
  by_cases h : t ∈ ((ofAlgAut σ)⁻¹ • v).toValuationSubring
  · have hv := value_of_mem h
    rw [eval_of_value hv, eq_comm, eval_some_iff, Place.hasValue_iff_mem_and_eq_or_ord_sub_pos]
    refine ⟨hm.mp h, ?_⟩
    have hc := ((Place.hasValue_iff_mem_and_eq_or_ord_sub_pos _ _ _).mp hv).2
    rcases hc with he | he
    · exact Or.inl ((congrArg σ he).trans (σ.commutes _))
    · right
      rw [← σ.commutes, ← map_sub, CurvePullback.ord_apply]
      exact he
  · rw [(eval_none_iff _ _).mpr h, (eval_none_iff _ _).mpr (mt hm.mpr h)]

theorem eval_affine (t : F) (v : Place K F) {a b : K} (ha : a ≠ 0) :
    eval (algebraMap K F a * t + algebraMap K F b) v =
      Option.map (fun x => a * x + b) (eval t v) := by
  by_cases h : t ∈ v.toValuationSubring
  · have hv := value_of_mem h
    rw [eval_of_value hv]
    exact eval_of_value (((v.hasValue_algebraMap a).mul hv).add (v.hasValue_algebraMap b))
  · rw [(eval_none_iff _ _).mpr h]
    apply (eval_none_iff _ _).mpr
    intro hm
    have hx := sub_mem hm (v.algebraMap_mem' b)
    rw [add_sub_cancel_right] at hx
    have hy := mul_mem (v.algebraMap_mem' a⁻¹) hx
    rw [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).mpr ha)] at hy
    exact h hy

theorem semiconj (σ : F ≃ₐ[K] F) {t : F} {a b : K} (ha : a ≠ 0)
    (heq : σ t = algebraMap K F a * t + algebraMap K F b) :
    Function.Semiconj (eval t) (fun v : Place K F => (ofAlgAut σ)⁻¹ • v)
      (Option.map fun x => a * x + b) := by
  intro v
  change eval t ((ofAlgAut σ)⁻¹ • v) = Option.map (fun x => a * x + b) (eval t v)
  rw [eval_pullback, heq, eval_affine t v ha]

end Q476.CurvePlaceProjection
