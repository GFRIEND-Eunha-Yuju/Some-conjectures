import PositiveOutsideCode
import PositiveCutEff
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

theorem can_cut_outside :
    Can (INPUT d w k r a : ℕ, INPUT rel : Fin w → ZeroJoin.Code,
      INPUT src : Fin k → ZeroJoin.Code, INPUT coeff : Fin a → qbar,
      INPUT P : Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r),
      INPUT u v : Eqns k, INPUT α : qbar, INPUT q : EqProjective, INPUT p : Poly,
      getE (CutFormula d rel src (Projected.decode P) (eval₂Hom (Int.castRingHom qbar) coeff)
        u v (Outside α q p))) := by
  eff_intro d w k r a rel src coeff P u v α q p
  have e : CutFormula d rel src (Projected.decode P) (eval₂Hom (Int.castRingHom qbar) coeff)
      u v (Outside α q p) ↔ CutFormula d rel src (Projected.decode (Projected.specialize coeff P))
        (RingHom.id qbar) u v ((Projected.decode (outsideCode α r q p)).Holds (RingHom.id qbar)) := by
    unfold CutFormula AllSources
    simp only [outsideCode_iff]
    simp only [← Projected.formula_iff, Projected.specialize_iff]
  rw [e]
  eff

#print axioms can_cut_outside
end
end Positive

