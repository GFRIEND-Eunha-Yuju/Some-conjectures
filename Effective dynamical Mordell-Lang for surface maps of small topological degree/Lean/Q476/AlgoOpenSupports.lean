import Q476.AlgoSampleMasks
import Q476.AlgoZariski

namespace Q476.Algo.SampleOracle

open scoped Q476.Algo.Zariski

variable {K C : Type*} [Field K] {d m : ℕ}

/-- A linear combination of forms of one degree defines a projective open. -/
theorem isOpen_support (B : Fin m → PolyExpr (Fin d) K)
    (homogeneous : ∃ N : ℕ, ∀ i, (B i).toMv.IsHomogeneous N) (c : Fin m → K) :
    IsOpen (support B c) := by
  obtain ⟨N, degree⟩ := homogeneous
  have form : (∑ i, MvPolynomial.C (c i) * (B i).toMv).IsHomogeneous N := by
    apply MvPolynomial.IsHomogeneous.sum
    exact fun i _ => (degree i).C_mul (c i)
  simpa only [support, eval_apply, PolyExpr.value_eq_eval, map_sum, map_mul,
    MvPolynomial.eval_C] using isOpen_homogeneous_ne form

/-- This is the three-support intersection condition in `MaskModel`. -/
theorem supports_irreducible (B : Fin m → PolyExpr (Fin d) K)
    (homogeneous : ∃ N : ℕ, ∀ i, (B i).toMv.IsHomogeneous N)
    (part : C → Set (NormalPoint K d)) (irred : ∀ a, IsPreirreducible (part a)) :
    ∀ a p q r, (part a ∩ support B p).Nonempty → (part a ∩ support B q).Nonempty →
      (part a ∩ support B r).Nonempty →
      ∃ y ∈ part a, y ∈ support B p ∧ y ∈ support B q ∧ y ∈ support B r := by
  intro a p q r hp hq hr
  have hq' := isOpen_support B homogeneous q
  have hr' := isOpen_support B homogeneous r
  exact irred a _ _ (isOpen_support B homogeneous p) (hq'.inter hr') hp
    (irred a _ _ hq' hr' hq hr)

end Q476.Algo.SampleOracle
