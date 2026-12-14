import Mathlib

namespace Q476.Growth

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

private theorem exists_rationalCoordinates (t : Fin r → K)
    (valid : ∃ b : Module.Basis (Fin r) ℚ K, ∀ i, t i = b i) (x : K) :
    ∃ c : Fin r → ℚ, (∑ i, c i • t i) = x := by
  obtain ⟨b, ht⟩ := valid
  refine ⟨fun i => b.repr x i, ?_⟩
  simpa only [ht] using b.sum_repr x

variable [DecidableEq K]

/-- Search rational vectors using only the supplied basis values and field equality. -/
def rationalCoordinates (t : Fin r → K)
    (valid : ∃ b : Module.Basis (Fin r) ℚ K, ∀ i, t i = b i) (x : K) : Fin r → ℚ :=
  Encodable.choose (exists_rationalCoordinates t valid x)

theorem rationalCoordinates_spec (t : Fin r → K)
    (valid : ∃ b : Module.Basis (Fin r) ℚ K, ∀ i, t i = b i) (x : K) :
    (∑ i, rationalCoordinates t valid x i • t i) = x :=
  Encodable.choose_spec (exists_rationalCoordinates t valid x)

theorem rationalCoordinates_eq_repr (t : Fin r → K)
    (valid : ∃ b : Module.Basis (Fin r) ℚ K, ∀ i, t i = b i)
    (b : Module.Basis (Fin r) ℚ K) (ht : ∀ i, t i = b i) (x : K) (i : Fin r) :
    rationalCoordinates t valid x i = b.repr x i := by
  have expansion := rationalCoordinates_spec t valid x
  simp only [ht] at expansion
  have coordinates := b.repr_sum_self (rationalCoordinates t valid x)
  rw [expansion] at coordinates
  exact (congrFun coordinates i).symm

/-- Decode by summing a rational linear combination of the given basis values. -/
@[instance_reducible] def fieldEncodable (t : Fin r → K)
    (valid : ∃ b : Module.Basis (Fin r) ℚ K, ∀ i, t i = b i) : Encodable K :=
  Encodable.ofLeftInverse (rationalCoordinates t valid)
    (fun c => ∑ i, c i • t i) (rationalCoordinates_spec t valid)

end Q476.Growth
