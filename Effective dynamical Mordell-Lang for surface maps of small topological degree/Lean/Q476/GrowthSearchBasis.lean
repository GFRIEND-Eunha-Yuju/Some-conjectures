import Q476.GrowthIntegralTest
import Q476.GrowthBasisSearch

namespace Q476.Growth.RationalTable

open NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (t : RationalTable K)

/-- Search over tuples of field elements, rational recovery matrices and
    integral certificates. Only the fixed rational basis is given as data. -/
def search :
    {v : Fin t.rank → K // (∀ i, IsIntegral ℤ (v i)) ∧
      ∃ b : Module.Basis (Fin t.rank) ℤ (𝓞 K), ∀ i, (b i : K) = v i} := by
  letI : Encodable K := fieldEncodable t.table t.valid
  let Trial := (Fin t.rank → K) × (Fin t.rank → Fin t.rank → ℚ) ×
    ℕ × (Fin t.rank → Fin t.rank → ℤ)
  let check : Trial → Prop := fun a =>
    t.ValidBasis a.1 (Matrix.of a.2.1) a.2.2.1 (Matrix.of a.2.2.2)
  letI : DecidablePred check := fun _ => by unfold check; infer_instance
  have succeeds : ∃ a : Trial, check a := by
    obtain ⟨v, M, D, L, h⟩ := t.basis_test_complete
    exact ⟨(v, (fun i j => M i j), D, (fun i j => L i j)), h⟩
  let a := Encodable.choose succeeds
  have valid : t.ValidBasis a.1 (Matrix.of a.2.1) a.2.2.1 (Matrix.of a.2.2.2) :=
    Encodable.choose_spec succeeds
  exact ⟨a.1, fun i => (t.integral_iff _).mp (valid.2.2.1 i), t.basis_test_sound valid⟩

def integerTable : BasisTable K where
  rank := t.rank
  rank_eq := t.rank_eq
  table := fun i => ⟨t.search.val i, t.search.property.1 i⟩
  valid := by
    obtain ⟨b, hb⟩ := t.search.property.2
    exact ⟨b, fun i => RingOfIntegers.ext (hb i).symm⟩

end Q476.Growth.RationalTable
