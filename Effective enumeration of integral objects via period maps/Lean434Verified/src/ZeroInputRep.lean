import IntRep
import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

@[implicit_reducible] def baseRep {U : Type} [CommRing U] {k : ℕ} (l : Fin k → U) : ERep U :=
  ERep.image ⇑(MvPolynomial.eval₂Hom (algebraMap ℤ U) l)

theorem can_base_eval :
    Can (ALL (U : Type) [CommRing U] (k : ℕ) (l : Fin k → U),
      letI := baseRep l
      getE (MvPolynomial.eval₂Hom (algebraMap ℤ U) l)) := by
  eff_intro U _ k l
  letI := baseRep l
  eff_intro p
  eff_change (FIND q : MvPolynomial (Fin k) ℤ,
    eval₂Hom (algebraMap ℤ U) l q = eval₂Hom (algebraMap ℤ U) l p)
  eff_use p
  · eff
  rfl

theorem can_base_generators :
    Can (ALL (U : Type) [CommRing U] (k : ℕ) (l : Fin k → U),
      letI := baseRep l
      getE l) := by
  eff_intro U _ k l
  letI := baseRep l
  eff_intro j
  eff_change (FIND q : MvPolynomial (Fin k) ℤ, eval₂Hom (algebraMap ℤ U) l q = l j)
  eff_use X j
  · eff
  simp

#print axioms can_base_eval
#print axioms can_base_generators
end
end ZeroJoin
