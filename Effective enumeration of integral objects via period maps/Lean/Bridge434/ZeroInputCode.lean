import Radical
import IntRep

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial

namespace ZeroJoin
noncomputable section

set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 400000

abbrev Code := PolyCode (PolyCode ℤ)

def unpack (k d : ℕ) : Code → MvPolynomial (Fin d) (MvPolynomial (Fin k) ℤ) :=
  decodePoly (decodePoly id k) d

def unpackSum (k d : ℕ) (c : Code) :
    MvPolynomial (Fin d ⊕ Fin d) (MvPolynomial (Fin k) ℤ) :=
  MvPolynomial.rename (@Fin.addCases d d (fun _ => Fin d ⊕ Fin d) Sum.inl Sum.inr)
    (unpack k (d + d) c)

theorem surjective_unpack (k d : ℕ) : Function.Surjective (unpack k d) :=
  surjective_decodePoly (decodePoly (id : ℤ → ℤ) k) d
    (surjective_decodePoly id k Function.surjective_id)

theorem surjective_unpackSum (k d : ℕ) : Function.Surjective (unpackSum k d) :=
  (MvPolynomial.rename_surjective (R := MvPolynomial (Fin k) ℤ)
    (finSumFinEquiv.symm : Fin (d + d) ≃ Fin d ⊕ Fin d)
    finSumFinEquiv.symm.surjective).comp (surjective_unpack k (d + d))

@[effect] theorem can_unpack :
    Can (INPUT k d : ℕ, getE (unpack k d)) := by
  unfold unpack
  eff

@[effect] theorem can_unpackSum :
    Can (INPUT k d : ℕ, getE (unpackSum k d)) := by
  unfold unpackSum
  eff

end
end ZeroJoin
