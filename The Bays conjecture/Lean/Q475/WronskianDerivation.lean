import Q475.WronskianDerivationEuler
import Q475.WronskianExtension

namespace Q475

/-- A characteristic-zero field of finite transcendence degree over an
algebraically closed field admits a derivation with that field of constants. -/
theorem exists_constant_field_derivation (K F : Type) [Field K] [Field F] [Algebra K F]
    [CharZero K] [CharZero F] [IsAlgClosed K] [FinTrdeg K F] :
    ∃ D : Derivation K F F, ∀ x : F, D x = 0 → ∃ k : K, algebraMap K F k = x := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis K F
  obtain ⟨c, hc⟩ := exists_euler_weights K s
  obtain ⟨D, hD⟩ := exists_derivation_transcendenceBasis hs c
  exact ⟨D, euler_constants hs hc D hD⟩

theorem functionFieldDerivations (F : IntermediateField (algebraicClosure ℚ ℂ) ℂ)
    (hF : F.FG) : ∃ D : Derivation (algebraicClosure ℚ ℂ) F F,
      ∀ x : F, D x = 0 → ∃ c : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) F c = x := by
  haveI : Algebra.EssFiniteType (algebraicClosure ℚ ℂ) F :=
    IntermediateField.essFiniteType_iff.mpr hF
  haveI : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  exact exists_constant_field_derivation (algebraicClosure ℚ ℂ) F

end Q475
