import TestPower60BranchForm
import TestPower60BranchPair

/-! # Pure dimensions on the closed intersection and on every ramified stage -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Wall58
open OAI.NumberTheory.Vojta.Geometry
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8200
set_option synthInstance.maxHeartbeats 650000

variable {X Y : Scheme.{0}} {ι : Type} {f : X ⟶ Sp ℂ} {D : ι → X.IdealSheafData}
    {p : Y ⟶ X} {d : ℕ}

/-- Flatness gives going down, and quasi-finiteness makes the map on chains
strict. Smoothness of the two structural morphisms, not of p, is used here. -/
lemma rdim_flat_finite (f : X ⟶ Sp ℂ) [Smooth f] (p : Y ⟶ X) [Flat p] [IsFinite p]
    [Smooth (p ≫ f)] (y : Y) : (p ≫ f).rdim y = f.rdim (p y) := by
  have he : Order.height (p y) = Order.height y :=
    le_antisymm (f.height_apply_le p y)
      (Order.height_le_height_apply_of_strictMono _ p.strictMono_of_locallyQuasiFinite y)
  apply Nat.cast_injective (R := ℕ∞)
  rw [(p ≫ f).rdim_eq, f.rdim_eq, he, p.coheight_of_flat_locallyQuasiFinite]

lemma rdim_closed [Smooth f] [IsClosedImmersion p] [PreconnectedSpace X]
    (dim : topologicalKrullDim X = d) (snc : f.SNC D) (w : Finset ι)
    (ker : p.ker = ⨆ j : (w : Set ι), D j.val) (y : Y) :
    (p ≫ f).rdim y = d - w.card := by
  have eq : f.rdim (p y) = d := Nat.cast_injective (R := WithBot ℕ∞)
    ((f.rdim_eq_dim (p y)).trans dim)
  rw [snc.rdim_stratum _ ker y] at eq
  change (p ≫ f).rdim y + Nat.card ↥w = d at eq
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at eq
  omega

#print axioms rdim_flat_finite
#print axioms rdim_closed
end Q478.Power60
