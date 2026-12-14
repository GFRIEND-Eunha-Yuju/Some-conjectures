import Mathlib
import Q476.GrowthField
import Q476.GrowthBasisSearch
import Q476.GrowthRealCode
import Q476.GrowthConjugate

/-! Finite number-field data for all projective height calculations. -/

namespace Q476.Growth

open NumberField

/-- Store one integer basis and two real codes per embedding and basis element.
    The embedding enumeration is used only in the proof. -/
structure NumberFieldCodes (K : Type*) [Field K] [NumberField K] where
  basis : BasisTable K
  re : Fin basis.rank → Fin basis.rank → RealCode
  im : Fin basis.rank → Fin basis.rank → RealCode
  correct : ∃ e : Fin basis.rank ≃ (K →+* ℂ), ∀ i j,
    (re i j).Represents (e i (basis.table j : K)).re ∧
    (im i j).Represents (e i (basis.table j : K)).im

theorem number_field_codes_exist (K : Type*) [Field K] [NumberField K] :
    Nonempty (NumberFieldCodes K) := by
  let t : BasisTable K := ⟨Module.finrank ℚ K, rfl, integer_basis K,
    integer_basis K, fun _ => rfl⟩
  let e : Fin t.rank ≃ (K →+* ℂ) :=
    (Fintype.equivFinOfCardEq (NumberField.Embeddings.card K ℂ)).symm
  choose re hre using fun (i j : Fin t.rank) =>
    exists_real_code (algebraic_parts (e i) (t.table j : K)).1
  choose im him using fun (i j : Fin t.rank) =>
    exists_real_code (algebraic_parts (e i) (t.table j : K)).2
  exact ⟨⟨t, re, im, e, fun i j => ⟨hre i j, him i j⟩⟩⟩

/-- Given a valid table, denominators, integral coordinates and interval
    refinements are computed by search and rational bisection. -/
def NumberFieldCodes.toFieldData {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (codes : NumberFieldCodes K) : FieldData K where
  rank := codes.basis.rank
  rank_eq := codes.basis.rank_eq
  den := fun x => (codes.basis.fraction x).1
  num := fun x => codes.basis.combine (codes.basis.fraction x).2
  positive := fun x => (codes.basis.fraction_spec x).1
  fraction := fun x => (codes.basis.fraction_spec x).2
  table := codes.basis.table
  encode := codes.basis.coordinates
  realPart := fun i j => (codes.re i j).interval
  imagPart := fun i j => (codes.im i j).interval
  correct := by
    obtain ⟨b, table⟩ := codes.basis.valid
    obtain ⟨e, he⟩ := codes.correct
    refine ⟨b, e, table, codes.basis.coordinates_spec b table, ?_, ?_⟩
    · intro i j
      rw [← table j]
      exact RealCode.encloses (he i j).1
    · intro i j
      rw [← table j]
      exact RealCode.encloses (he i j).2

end Q476.Growth
