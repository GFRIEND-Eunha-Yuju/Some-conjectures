import OAI.NumberTheory.Transcendence.Eff.Algebraic
import OAI.NumberTheory.Transcendence.Eff.Search

/-! Testing powers and returning a root over a represented coefficient field. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective
open Polynomial
noncomputable section

/-- Reducing root existence to a finite list in an ambient field. -/
theorem power_roots_in_range {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (d : ℕ) (x : K) (hd : d ≠ 0) :
    (∃ z ∈ (X ^ d - C (f x)).roots, z ∈ Set.range f) ↔ ∃ y : K, y ^ d = x := by
  have hn : (X : L[X]) ^ d - C (f x) ≠ 0 := by
    intro h
    have he := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow, natDegree_C] at he
    exact hd he
  have hroot (z : L) : z ∈ (X ^ d - C (f x)).roots ↔ z ^ d = f x := by
    rw [mem_roots hn, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  constructor
  · rintro ⟨_, hz, y, rfl⟩
    exact ⟨y, f.injective ((map_pow f y d).trans ((hroot _).mp hz))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨f y, (hroot _).mpr (map_pow f y d).symm, y, rfl⟩

/-- An effective embedding into an enumerable algebraically closed field
with a decidable image suffices. -/
theorem effective_power_embed :
    Can (ALL (K L : Type*) [Field K] [Field L] [IsAlgClosed L] [ERep K] [ERep L],
      enumField L ⟶ₑ INPUT f : K →+* L, getE (fun z => z ∈ Set.range f) ⟶ₑ
      INPUT (d : ℕ) (x : K), ALL (_ : d ≠ 0), getE (∃ y : K, y ^ d = x)) := by
  eff_intro' K L f d x hd
  eff_via ∃ z ∈ (X ^ d - C (f x)).roots, z ∈ Set.range f
  · eff
  · exact propext (power_roots_in_range f d x hd)

theorem effective_power_coeff [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, coeffData K ⟶ₑ INPUT (d : ℕ) (x : K),
      ALL (_ : d ≠ 0), getE (∃ y : K, y ^ d = x)) := by
  let : GQOrbit := GQOrbit.assemblyStep
  eff_intro K hK d x hd
  let f := IntermediateField.inclusion hK.can.le_qbar_of_coeffData
  eff_apply effective_power_embed K qbar f.toRingHom d x hd
  · eff
  · eff_intro y
    eff_change getE y
    eff
  · eff_intro y
    eff_via (y : ℂ) ∈ K
    · eff
    · apply propext
      exact ⟨fun h => ⟨⟨_, h⟩, Subtype.ext rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  · eff
  · eff

theorem effective_power_witness :
    Can (ALL (K : Type*) [Field K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ INPUT (d : ℕ) (x : K),
      ALL (_ : ∃ y : K, y ^ d = x), FIND y : K, y ^ d = x) := by
  eff_intro' K d x h
  eff_search
  · exact h
  · eff
  · eff_intro y
    eff_apply can_semi_of_decide
    eff

/-- One machine returns none exactly on the negative branch and a root on
the positive branch. The zero input is included. -/
theorem effective_power_result [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, coeffData K ⟶ₑ INPUT (d : ℕ) (x : K),
      ALL (_ : d ≠ 0), FIND z : Option K,
        (z = none ∧ ¬ ∃ y : K, y ^ d = x) ∨ ∃ y : K, z = some y ∧ y ^ d = x) := by
  let : GQOrbit := GQOrbit.assemblyStep
  eff_intro K hK d x hd
  eff_cases h : ∃ y : K, y ^ d = x
  · eff_apply effective_power_coeff K d x hd <;> eff
  · eff_obtain y hy := effective_power_witness K d x h
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use some y
    · eff
    · exact Or.inr ⟨y, rfl, hy⟩
  · eff_use none
    · eff
    · exact Or.inl ⟨rfl, h⟩

theorem effective_power_nf [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, nfData K ⟶ₑ INPUT (d : ℕ) (x : K),
      ALL (_ : d ≠ 0), FIND z : Option K,
        (z = none ∧ ¬ ∃ y : K, y ^ d = x) ∨ ∃ y : K, z = some y ∧ y ^ d = x) := by
  eff_intro' K d x hd
  eff_apply effective_power_result K d x hd <;> eff

end
end Q474.Arithmetic
