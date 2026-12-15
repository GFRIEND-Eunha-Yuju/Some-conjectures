import PositiveFinite
import Mathlib
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External
open scoped Classical
namespace Positive
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
noncomputable section

def rank {n : ℕ} (f : Eqns n) : (Ideal (MvPolynomial (Fin n) qbar))ᵒᵈ :=
  OrderDual.toDual (vanishingIdeal qbar (points f))

theorem rank_lt {n : ℕ} {f g : Eqns n} (h : points g ⊂ points f) :
    rank g < rank f := by
  change vanishingIdeal qbar (points f) < vanishingIdeal qbar (points g)
  refine lt_of_le_not_ge (fun p hp => mem_vanishingIdeal_iff.mpr
    fun x hx => mem_vanishingIdeal_iff.mp hp x (h.1 hx)) ?_
  intro e
  apply h.2
  intro x hx p hp
  have he : p ∈ vanishingIdeal qbar (points g) :=
    mem_vanishingIdeal_iff.mpr fun y hy => hy p hp
  exact mem_vanishingIdeal_iff.mp (e he) x hx

theorem rank_wf (n : ℕ) :
    WellFounded ((· < ·) : (Ideal (MvPolynomial (Fin n) qbar))ᵒᵈ → _ → Prop) := by
  let R := MvPolynomial (Fin n) qbar
  change WellFounded ((· > ·) : Submodule R R → Submodule R R → Prop)
  exact wellFounded_gt

#print axioms rank_lt
#print axioms rank_wf
end
end Positive



