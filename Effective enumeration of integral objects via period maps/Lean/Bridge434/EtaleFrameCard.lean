import CechPrincipal
import CechEquivariant
import Mathlib.SetTheory.Cardinal.Finite

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 1800000

variable {S A T : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} [Etale a] [Surjective a] [GroupoidLaws D]

def anchorFiberEquiv {z : T ⟶ D.U} (F : d.Frame b) (hz : F.anchor = z) :
    {r : T ⟶ D.R // r ≫ D.s = z ∧ r ≫ D.t = z} ≃
      {G : d.Frame b // G.anchor = z} := by
  let actAt : {r : T ⟶ D.R // r ≫ D.s = z ∧ r ≫ D.t = z} →
      {G : d.Frame b // G.anchor = z} := fun r =>
    ⟨F.act r.val ((F.canAct_iff _).mpr (r.property.2.trans hz.symm)),
      (F.anchor_act _ _).trans r.property.1⟩
  refine Equiv.ofBijective actAt ⟨?_, ?_⟩
  · intro r s h
    apply Subtype.ext
    apply ((actAt s).val.principal F).unique
    · exact ⟨(F.canAct_iff _).mpr (r.property.2.trans hz.symm), congrArg Subtype.val h⟩
    · exact ⟨(F.canAct_iff _).mpr (s.property.2.trans hz.symm), rfl⟩
  · intro G
    obtain ⟨r, ⟨hr, he⟩, _⟩ := G.val.principal F
    have hs : r ≫ D.s = z := (F.anchor_act r hr).symm.trans
      ((congrArg (fun H : d.Frame b => H.anchor) he).trans G.property)
    exact ⟨⟨r, hs, ((F.canAct_iff r).mp hr).trans hz⟩, Subtype.ext he⟩

theorem anchorFiber_card {z : T ⟶ D.U} (h : ∃ F : d.Frame b, F.anchor = z) :
    Nat.card {G : d.Frame b // G.anchor = z} =
      Nat.card {r : T ⟶ D.R // r ≫ D.s = z ∧ r ≫ D.t = z} := by
  obtain ⟨F, hz⟩ := h
  exact Nat.card_congr (anchorFiberEquiv F hz).symm

#print axioms anchorFiber_card
end
end Bridge434.Cech.Datum.Frame
