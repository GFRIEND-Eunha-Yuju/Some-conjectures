import PositiveMatrixEff
import PositiveTargetSearch
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

def MatrixSearch (g : Coeff × EqProjective →. Poly) (d : ℕ) {w : ℕ}
    (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code) (coeff : Fin a → qbar)
    (n r : ℕ) (u v : Eqns k) (α : qbar) (c : Coeff) (good : EqProjective → Prop) : Prop :=
  ∃ (m l : ℕ) (P : Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r))
    (H : Fin m → Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) (MvPolynomial (Fin a) ℤ)),
    MatrixTest (eval₂Hom (Int.castRingHom qbar) coeff) (Projected.decode P)
      (fun i => Projected.decode (H i)) C ∧ TargetSearch g d rel src coeff P u v α c good

theorem semi_matrix_search (g : Coeff × EqProjective →. Poly) (hg : Partrec g) :
    Can (INPUT d w k r a n : ℕ, INPUT rel : Fin w → ZeroJoin.Code,
      INPUT src : Fin k → ZeroJoin.Code, INPUT coeff : Fin a → qbar,
      INPUT u v : Eqns k, INPUT α : qbar, INPUT c : Coeff,
      ALL (good : EqProjective → Prop) (_ : ∀ q, good q → (g (c,q)).Dom),
      (INPUT q, semi (good q)) ⟶ₑ semi (MatrixSearch g d rel src coeff n r u v α c good)) := by
  let run := semi_target_search g hg
  eff_intro d w k r a n rel src coeff u v α c good dom hgood
  unfold MatrixSearch
  eff_apply can_semi_exists
  · eff
  eff_intro m
  eff_apply can_semi_exists
  · eff
  eff_intro l
  eff_apply can_semi_exists
  · eff
  eff_intro P
  eff_apply can_semi_exists
  · eff
  eff_intro H
  eff_apply can_semi_exists
  · eff
  eff_intro C
  eff_apply can_semi_and
  · eff_have ht : getE (MatrixTest (eval₂Hom (Int.castRingHom qbar) coeff) (Projected.decode P)
        (fun i => Projected.decode (H i)) C)
    · eff_apply can_matrix_test a k r n m l coeff P H C <;> eff
    eff
  eff_intro _
  eff_apply run d w k r a rel src coeff P u v α c good dom
  all_goals eff

#print axioms semi_matrix_search
end
end Positive
