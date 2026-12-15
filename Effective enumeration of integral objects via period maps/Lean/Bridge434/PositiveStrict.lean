import PositiveFinite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External
open scoped Classical
namespace Positive
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
noncomputable section

theorem subset_iff {n : ℕ} (f g : Eqns n) :
    points g ⊆ points f ↔ ∀ p ∈ f, p ∈ (Ideal.span {q | q ∈ g}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := qbar) (Ideal.span {q | q ∈ g})]
  constructor
  · intro h p hp
    apply mem_vanishingIdeal_iff.mpr
    exact fun x hx => h (fun q hq => mem_zeroLocus_iff.mp hx q (Ideal.subset_span hq)) p hp
  · intro h x hx p hp
    have e : Ideal.span {q | q ∈ g} ≤ RingHom.ker (aeval x) :=
      Ideal.span_le.mpr (fun q hq => hx q hq)
    exact mem_vanishingIdeal_iff.mp (h p hp) x (mem_zeroLocus_iff.mpr fun q hq => e hq)

@[effect] theorem can_subset :
    Can (INPUT n : ℕ, INPUT f g : Eqns n, getE (points g ⊆ points f)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  eff_intro n f g
  rw [subset_iff]
  eff_have hj : getE (Ideal.span {q | q ∈ g}).radical
  · eff
  eff_obtain u hu := hj
  change Ideal.span {p | p ∈ u} = (Ideal.span {q | q ∈ g}).radical at hu
  rw [← hu]
  eff

@[effect] theorem can_strict :
    Can (INPUT n : ℕ, INPUT f g : Eqns n, getE (points g ⊂ points f)) := by
  eff_intro n f g
  rw [Set.ssubset_def]
  eff

#print axioms can_strict
end
end Positive
