import PositiveGaloisDescend
import PositiveStrict
import OAI.NumberTheory.Transcendence.Eff.Galois

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem can_galois_equations :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT k : ℕ, INPUT f : Eqns k, ALL (_ : GaloisStable K f),
      FIND g : List (MvPolynomial (Fin k) K),
        points (g.map (MvPolynomial.map (inclQbar K).toRingHom)) = points f) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro K _ hK k f hf
  eff_have hen : enumerate K
  · eff_apply can_enumerate_coeff K
    eff
  eff_have hi : getE (inclQbar K).toRingHom
  · eff_intro a
    eff_change getE (inclQbar K a)
    eff
  eff_search
  · exact galois_equations K f hf
  · eff
  · eff_intro g
    rw [Set.Subset.antisymm_iff]
    eff

#print axioms can_galois_equations
end Positive
