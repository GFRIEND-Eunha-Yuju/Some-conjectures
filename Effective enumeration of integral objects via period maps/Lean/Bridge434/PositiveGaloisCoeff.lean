import Mathlib
namespace Positive
noncomputable section
open scoped Classical
variable {L : Type} [Field L] {k : ℕ}

def coeffList (P : Polynomial (MvPolynomial (Fin k) L)) :=
  P.support.toList.map P.coeff

theorem coeffList_zero_iff (P : Polynomial (MvPolynomial (Fin k) L)) (x : Fin k → L) :
    Polynomial.map (MvPolynomial.aeval x).toRingHom P = 0 ↔
      ∀ r ∈ coeffList P, MvPolynomial.aeval x r = 0 := by
  constructor
  · intro h r hr
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hr
    have e := congrArg (fun Q : Polynomial L => Q.coeff n) h
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at e
    exact e
  · intro h
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n ∈ P.support
    · exact h _ (List.mem_map_of_mem (Finset.mem_toList.mpr hn))
    rw [Polynomial.notMem_support_iff.mp hn, map_zero]

#print axioms coeffList_zero_iff
end
end Positive
