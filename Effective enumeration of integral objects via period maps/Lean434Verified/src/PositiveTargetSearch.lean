import PositiveOutsideEff
import PositiveGeoTest
import PositiveSearch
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

def TargetSearch (g : Coeff × EqProjective →. Poly) (d : ℕ) {w : ℕ}
    (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code) (coeff : Fin a → qbar)
    (P : Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r))
    (u v : Eqns k) (α : qbar) (c : Coeff) (good : EqProjective → Prop) : Prop :=
  ∃ q, good q ∧ ∃ p ∈ g (c,q), CutFormula d rel src (Projected.decode P)
    (eval₂Hom (Int.castRingHom qbar) coeff) u v (Outside α q p)

theorem semi_target_search (g : Coeff × EqProjective →. Poly) (hg : Partrec g) :
    Can (INPUT d w k r a : ℕ, INPUT rel : Fin w → ZeroJoin.Code,
      INPUT src : Fin k → ZeroJoin.Code, INPUT coeff : Fin a → qbar,
      INPUT P : Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r),
      INPUT u v : Eqns k, INPUT α : qbar, INPUT c : Coeff,
      ALL (good : EqProjective → Prop) (_ : ∀ q, good q → (g (c,q)).Dom),
      (INPUT q, semi (good q)) ⟶ₑ semi (TargetSearch g d rel src coeff P u v α c good)) := by
  have run : Can (INPUT t, ALL (_ : (g t).Dom), FIND p, p ∈ g t) :=
    (can_param_iff_partrec (fun t => (g t).Dom) (fun t _ p => p ∈ g t)).mpr
      ⟨g,hg,fun t ht => ⟨(g t).get ht,Part.get_mem ht,Part.get_mem ht⟩⟩
  eff_intro d w k r a rel src coeff P u v α c good dom hgood
  unfold TargetSearch
  eff_apply can_semi_exists
  · eff
  eff_intro q
  eff_apply can_semi_and
  · eff_apply hgood q
    eff
  eff_intro hq
  eff_obtain p hp := run (c,q) (dom q hq)
  · eff
  eff_semi_via CutFormula d rel src (Projected.decode P)
    (eval₂Hom (Int.castRingHom qbar) coeff) u v (Outside α q p)
  · eff_have hc : getE (CutFormula d rel src (Projected.decode P)
        (eval₂Hom (Int.castRingHom qbar) coeff) u v (Outside α q p))
    · eff_apply can_cut_outside d w k r a rel src coeff P u v α q p <;> eff
    eff
  constructor
  · exact fun h => ⟨p,hp,h⟩
  · rintro ⟨z,hz,h⟩
    rwa [Part.mem_unique hp hz]

#print axioms semi_target_search
end
end Positive
