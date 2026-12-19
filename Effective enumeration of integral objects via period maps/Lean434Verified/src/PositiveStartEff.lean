import PositiveFinite
import IntRep
import OAI.NumberTheory.Transcendence.Eff.Galois

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField
namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

def startMap (K : IntermediateField ℚ ℂ) [NumberField K] : 𝓞 K →+* qbar :=
  (IntermediateField.inclusion (nf_le_qbar K)).toRingHom.comp (algebraMap (𝓞 K) K)

def startEqns {K : IntermediateField ℚ ℂ} [NumberField K] {U : Type}
    [CommRing U] [Algebra (𝓞 K) U] {k m : ℕ}
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m)) : Eqns k :=
  List.ofFn fun j => MvPolynomial.map (startMap K) (Q.relation j)

@[effect] theorem can_start_map :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], getE (startMap K)) := by
  eff_intro K _ a
  eff_change getE (a : K)
  eff

theorem can_start_eqns :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (U : Type)
      [CommRing U] [Algebra (𝓞 K) U], INPUT k m : ℕ,
      ALL Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m),
      getE Q.relation ⟶ₑ getE (startEqns Q)) := by
  eff_intro K _ U _ _ k m Q h
  unfold startEqns
  eff

#print axioms can_start_map
#print axioms can_start_eqns
end
end Positive
