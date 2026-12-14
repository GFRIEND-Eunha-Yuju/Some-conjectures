import Q474.Decision.ResidueState
import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace Q474.Decision

variable {R K ι : Type*} [CommRing R] [Field K]

/-- Clear one denominator inside the image of a subring. -/
theorem integral_iff_mod_zero (embed : R →+* K) (inj : Function.Injective embed)
    (d : R) (hd : d ≠ 0) (z : R) :
    (∃ x : R, embed x = embed z / embed d) ↔
      Ideal.Quotient.mk (Ideal.span {d}) z = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hn : embed d ≠ 0 := fun h => hd (inj (h.trans (map_zero embed).symm))
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, inj ?_⟩
    rw [map_mul, mul_comm]
    exact ((eq_div_iff hn).mp hx).symm
  · rintro ⟨x, rfl⟩
    refine ⟨x, (eq_div_iff hn).mpr ?_⟩
    rw [map_mul, mul_comm]

theorem cleared_sum_correct [Fintype ι]
    (embed : R →+* K) (inj : Function.Injective embed) (d : R) (hd : d ≠ 0)
    [DecidableEq (R ⧸ Ideal.span {d})]
    (coeff : ι → List R) (base : ι → R) (n : ℕ) :
    let f := Ideal.Quotient.mk (Ideal.span {d})
    residueTest (fun i => (coeff i).map f)
      ((residueStep (fun i => f (base i)))^[n] (residueInitial (R ⧸ Ideal.span {d}) ι)) = true ↔
      ∃ x : R, embed x = embed (expSum coeff base n) / embed d := by
  dsimp only
  rw [residueTest_iff, integral_iff_mod_zero embed inj d hd]

end Q474.Decision
