import Mathlib

/-! Integer coordinates and denominators from a fixed integral basis. -/

namespace Q476.Growth

open NumberField

structure BasisTable (K : Type*) [Field K] [NumberField K] where
  rank : ℕ
  rank_eq : rank = Module.finrank ℚ K
  table : Fin rank → 𝓞 K
  valid : ∃ b : Module.Basis (Fin rank) ℤ (𝓞 K), ∀ i, table i = b i

namespace BasisTable

variable {K : Type*} [Field K] [NumberField K] (t : BasisTable K)

def combine (s : Fin t.rank → ℤ) : 𝓞 K :=
  ∑ i, s i • t.table i

theorem spans (z : 𝓞 K) : ∃ s, t.combine s = z := by
  obtain ⟨b, h⟩ := t.valid
  refine ⟨fun i => b.repr z i, ?_⟩
  simp only [combine, h]
  exact b.sum_repr z

theorem numerator_exists (x : K) :
    ∃ a : ℕ × (Fin t.rank → ℤ), a.1 ≠ 0 ∧ (a.1 : K) * x = (t.combine a.2 : K) := by
  obtain ⟨n, hn, z, hz, _⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  obtain ⟨s, hs⟩ := t.spans z
  exact ⟨(n, s), hn, hz.trans (congrArg (fun w : 𝓞 K => (w : K)) hs.symm)⟩

variable [DecidableEq K]

def fraction (x : K) : ℕ × (Fin t.rank → ℤ) :=
  Encodable.choose (t.numerator_exists x)

theorem fraction_spec (x : K) :
    (t.fraction x).1 ≠ 0 ∧ ((t.fraction x).1 : K) * x = (t.combine (t.fraction x).2 : K) :=
  Encodable.choose_spec (t.numerator_exists x)

theorem coordinates_exist (z : 𝓞 K) : ∃ s, (t.combine s : K) = (z : K) := by
  obtain ⟨s, hs⟩ := t.spans z
  exact ⟨s, congrArg (fun w : 𝓞 K => (w : K)) hs⟩

def coordinates (z : 𝓞 K) : Fin t.rank → ℤ :=
  Encodable.choose (t.coordinates_exist z)

theorem coordinates_spec (b : Module.Basis (Fin t.rank) ℤ (𝓞 K))
    (table : ∀ i, t.table i = b i) (z : 𝓞 K) (j : Fin t.rank) :
    t.coordinates z j = b.repr z j := by
  have sum : t.combine (t.coordinates z) = z :=
    RingOfIntegers.ext (Encodable.choose_spec (t.coordinates_exist z))
  have entry := congrArg (b.coord j) sum
  simp only [combine, table, map_sum, map_zsmul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply] at entry
  simpa [eq_comm] using entry

end BasisTable

end Q476.Growth
