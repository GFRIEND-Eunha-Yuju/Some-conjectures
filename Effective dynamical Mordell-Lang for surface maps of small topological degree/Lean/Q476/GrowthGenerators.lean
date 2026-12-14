import Mathlib

namespace Q476.Growth

open NumberField

/-- Multiplying each ideal generator by all the integral basis elements
gives a generating family for the underlying integer lattice. -/
theorem ideal_generators {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (y : Fin d → 𝓞 K) (b : Module.Basis (Fin r) ℤ (𝓞 K)) (z : 𝓞 K) :
    z ∈ Ideal.span (Set.range y) ↔
      ∃ c : Fin d × Fin r → ℤ, ∑ ik, c ik • (y ik.1 * b ik.2) = z := by
  have regroup (c : Fin d × Fin r → ℤ) :
      ∑ ik, c ik • (y ik.1 * b ik.2) =
        ∑ i, (∑ k, c (i, k) • b k) * y i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change c (i, k) • (y i * b k) = (c (i, k) • b k) * y i
    rw [smul_mul_assoc, mul_comm (b k)]
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun ik => b.repr (a ik.1) ik.2, ?_⟩
    rw [regroup]
    refine Eq.trans ?_ ha
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun u : 𝓞 K => u * y i) (b.sum_repr (a i))
  · rintro ⟨c, hc⟩
    exact ⟨fun i => ∑ k, c (i, k) • b k, (regroup c).symm.trans hc⟩

end Q476.Growth
