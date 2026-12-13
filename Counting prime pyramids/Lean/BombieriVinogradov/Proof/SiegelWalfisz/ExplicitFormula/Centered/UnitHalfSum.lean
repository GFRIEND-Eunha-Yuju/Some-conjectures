import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Definitions
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Unit-point Chebyshev half-sum

This module evaluates the centering value of the half-weighted character
Chebyshev sum.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz
local instance compatSet7a31d7f05fa1424c {α : Type*} : CoeFun (Set α) (fun _ => α → Prop) := ⟨fun s x => x ∈ s⟩

/-- The half-weighted character Chebyshev sum vanishes at one. -/
theorem characterChebyshevHalfSum_one
    {N : Nat} (chi : DirichletCharacter Complex N) :
    characterChebyshevHalfSum 1 chi = 0 := by
  simp [characterChebyshevHalfSum, twistedMangoldtSequence]

end BombieriVinogradov.SiegelWalfisz
