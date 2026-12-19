import IdealTest
import Mathlib.RingTheory.Nullstellensatz

namespace OAI.NumberTheory.Transcendence.Effective

open MvPolynomial
open scoped Classical
noncomputable section

abbrev System478 := ℕ × List (PolyCode RatCode)

def hasPoint478 (s : System478) : Bool :=
  !(test478 (s.1, s.2, [([], (1,1))]))

theorem hasPoint478_computable : Computable hasPoint478 := by
  apply eff_iff_computable.mp
  have ht := eff_iff_computable.mpr test478_computable
  unfold hasPoint478
  eff

theorem hasPoint478_correct (s : System478) (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosed Ω] :
    hasPoint478 s = true ↔ ∃ x : Fin s.1 → Ω,
      ∀ p ∈ s.2, aeval x (decodePoly decodeRat s.1 p) = 0 := by
  let polys := s.2.map (decodePoly decodeRat s.1)
  let I := Ideal.span {p | p ∈ polys}
  have one : decodePoly decodeRat s.1 [([], (1,1))] = 1 := by
    simp [decodePoly, decodeRat]
  unfold hasPoint478 test478
  simp only [one, Bool.not_eq_true', decide_eq_false_iff_not]
  change (1 : MvPolynomial (Fin s.1) ℚ) ∉ I ↔ _
  have h : (zeroLocus Ω I).Nonempty ↔ (1 : MvPolynomial (Fin s.1) ℚ) ∉ I := by
    constructor
    · rintro ⟨x, hx⟩ hi
      have hh : aeval x (1 : MvPolynomial (Fin s.1) ℚ) = 0 := hx 1 hi
      simpa using hh
    · intro hi
      by_contra he
      have hr : (1 : MvPolynomial (Fin s.1) ℚ) ∈ I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω) I]
        intro x hx
        exact (he ⟨x, hx⟩).elim
      obtain ⟨n, hn⟩ := hr
      exact hi (by simpa using hn)
  rw [← h]
  simp [I, zeroLocus_span, Set.Nonempty, polys]

#print axioms hasPoint478_computable
#print axioms hasPoint478_correct
end
end OAI.NumberTheory.Transcendence.Effective

