import Q476.AlgoRationalStep
import Q476.AlgoLocalDivision

namespace Q476.Algo.LocalCharts

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

theorem valid_of_equations (prime : (equationIdeal E).IsPrime)
    (homogeneous : ∀ q ∈ E, ∃ n, q.toMv.IsHomogeneous n)
    (generic : ∃ i, (F i).toMv ∉ equationIdeal E)
    (degree : ∃ n, ∀ i, (F i).toMv.IsHomogeneous n) : InputValid E F := by
  refine ⟨prime, ?_, ?_, degree⟩
  · apply Ideal.homogeneous_span
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨n, hn⟩ := homogeneous q hq
    exact ⟨n, hn⟩
  · obtain ⟨i, hi⟩ := generic
    intro hz
    exact hi (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i))

variable (h : InputValid E F) (p : NormalPoint K d)
  (v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K)
  (factor : ∀ P, v (coordinateMap E P) = eval p.val P)
include factor

theorem rationalStep_domain :
    (rationalStep E F h p).isSome = true ↔
      RegularAt (classes (coordinateMap E) F) (RingHom.ker v) := by
  letI : (equationIdeal E).IsPrime := h.prime
  rw [rationalStep, if_pos ((point_factor_iff E p).mpr ⟨v, factor⟩),
    Option.isSome_iff_exists, ← represents_iff_regular _ h.generic v]
  exact exists_congr fun q => atlas_step_iff E F h p q v factor

theorem rationalStep_original (nonzero : chartValue F p.val ≠ 0) :
    rationalStep E F h p = some (decode ⟨chartValue F p.val, nonzero⟩) := by
  letI : (equationIdeal E).IsPrime := h.prime
  apply (rationalStep_iff E F h p _).mpr
  refine ⟨v, factor, classes (coordinateMap E) F, fun i j => mul_comm _ _, ?_⟩
  rw [value_classes (coordinateMap E) v p factor F]
  exact ⟨nonzero, rfl⟩

/-- Every homogeneous tuple representing the same rational map gives
the computed value wherever it is nonzero. -/
theorem rationalStep_extension (G : Fin d → PolyExpr (Fin d) K)
    (valid : Cross (classes (coordinateMap E) F) (classes (coordinateMap E) G))
    (nonzero : chartValue G p.val ≠ 0) :
    rationalStep E F h p = some (decode ⟨chartValue G p.val, nonzero⟩) := by
  letI : (equationIdeal E).IsPrime := h.prime
  apply (rationalStep_iff E F h p _).mpr
  refine ⟨v, factor, classes (coordinateMap E) G, valid, ?_⟩
  rw [value_classes (coordinateMap E) v p factor G]
  exact ⟨nonzero, rfl⟩

end Q476.Algo.LocalCharts
