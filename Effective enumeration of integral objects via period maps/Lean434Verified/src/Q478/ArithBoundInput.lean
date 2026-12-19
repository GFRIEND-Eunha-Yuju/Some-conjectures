import Q478.ArithBoundTrace
import Q478.ArithBoundScale
import Q478.ArithBoundDenom

namespace Q478.Arith

/-- This expression uses only the supplied rational coefficient list. -/
noncomputable def inputDiscrBound (l : List (ℤ × ℕ)) : ℕ :=
  companionTraceBound (decodeCoeff l) (codeDenominator l : ℚ)

theorem discr_le_inputDiscrBound {K : Type} [Field K] [NumberField K]
    (α : K) (l : List (ℤ × ℕ)) (hp : decodeCoeff l = minpoly ℚ α)
    (hgen : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤) :
    (NumberField.discr K).natAbs ≤ inputDiscrBound l := by
  have hi : IsIntegral ℤ ((codeDenominator l : ℚ) • α) := by
    apply scaled_generator_integral
    rw [← hp]
    exact codeDenominator_clears l
  have hd : (codeDenominator l : ℚ) ≠ 0 := by
    exact_mod_cast (codeDenominator_pos l).ne'
  obtain ⟨P, hP⟩ : ∃ P : PowerBasis ℚ K, P.gen = α := by
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsSeparable.isIntegral ℚ α)
    exact ⟨pb.map ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv), rfl⟩
  unfold inputDiscrBound
  rw [hp, ← hP]
  exact discr_le_companionTraceBound P _ hd (by rw [hP]; exact hi)

theorem abs_discr_le_inputDiscrBound {K : Type} [Field K] [NumberField K]
    (α : K) (l : List (ℤ × ℕ)) (hp : decodeCoeff l = minpoly ℚ α)
    (hgen : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤) :
    |NumberField.discr K| ≤ (inputDiscrBound l : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast discr_le_inputDiscrBound α l hp hgen

end Q478.Arith
