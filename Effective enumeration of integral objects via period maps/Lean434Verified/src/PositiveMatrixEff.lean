import PositiveMatrixSpecialize
import PositiveCoverTransfer
import PositiveOrthEff
import PositiveDiagEff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

attribute [local effect] can_diag_test can_orth_test can_cover_formula
theorem can_matrix_test :
    Can (INPUT a k r n m l : ℕ, INPUT coeff : Fin a → qbar,
      INPUT P : Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r),
      INPUT H : Fin m → Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n),
      INPUT C : Fin m → Bool → Fin n → Fin l → Fin l →
        MvPolynomial (Fin k ⊕ Fin m) (MvPolynomial (Fin a) ℤ),
      getE (MatrixTest (eval₂Hom (Int.castRingHom qbar) coeff) (Projected.decode P)
        (fun i => Projected.decode (H i)) C)) := by
  letI := Q478.External.enum_algebraic
  eff_intro a k r n m l coeff P H C
  rw [matrix_specialize, cover_transfer]
  eff

#print axioms can_matrix_test
end
end Positive
