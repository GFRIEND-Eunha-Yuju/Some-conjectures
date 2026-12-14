import Q474.Decision.LocalTable

namespace Q474.Decision

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- If both the coefficients and the bases are integral at a place, its
    test can be omitted for the whole sequence. -/
theorem expSum_mem (O : Subring K) (coeff : ι → List O) (base : ι → O) (n : ℕ) :
    expSum (fun i => (coeff i).map O.subtype) (fun i => O.subtype (base i)) n ∈ O := by
  rw [expSum_map]
  exact (expSum coeff base n).property

variable (O : Subring K) (d : O) [Fintype (O ⧸ Ideal.span {d})]
    [DecidableEq (O ⧸ Ideal.span {d})]

/-- One test at a subring with finite reduction by the clearing denominator. -/
def subringTable (coeff : ι → List O) (base : ι → O) : PeriodicTable :=
  let f := Ideal.Quotient.mk (Ideal.span {d})
  residueTable (fun i => (coeff i).map f) (fun i => f (base i))

theorem subringTable_pos (coeff : ι → List O) (base : ι → O) :
    0 < (subringTable O d coeff base).period := by
  unfold subringTable
  exact residueTable_pos _ _

theorem subringTable_iff (hd : d ≠ 0) (coeff : ι → List O) (base : ι → O) (n : ℕ) :
    (subringTable O d coeff base).accept n = true ↔
      O.subtype (expSum coeff base n) / O.subtype d ∈ O := by
  have hi : Function.Injective O.subtype := fun _ _ h => Subtype.ext h
  refine (residueTable_integral O.subtype hi d hd coeff base n).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact x.property
  · exact fun h => ⟨⟨_, h⟩, rfl⟩

end Q474.Decision
