import GaloisMatchCocycle

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

variable {S A T : Scheme.{u}} {D : Atlas S} [GroupoidLaws D]
    {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
    {b : T ⟶ S} (F : d.Frame b)

def targetEquiv : {r : T ⟶ D.R // r ≫ D.t = F.anchor} ≃ d.Frame b := by
  refine Equiv.ofBijective (fun r => F.act r.val ((F.canAct_iff _).mpr r.property)) ⟨?_, ?_⟩
  · intro r s e
    apply Subtype.ext
    exact ((F.act s.val ((F.canAct_iff _).mpr s.property)).principal F).unique
      ⟨(F.canAct_iff _).mpr r.property, e⟩ ⟨(F.canAct_iff _).mpr s.property, rfl⟩
  · intro G
    obtain ⟨r, ⟨hr, he⟩, _⟩ := G.principal F
    exact ⟨⟨r, (F.canAct_iff _).mp hr⟩, he⟩

theorem targetEquiv_apply (r : {r : T ⟶ D.R // r ≫ D.t = F.anchor}) :
    F.targetEquiv r = F.act r.val ((F.canAct_iff _).mpr r.property) := rfl

theorem targetEquiv_anchor (r : {r : T ⟶ D.R // r ≫ D.t = F.anchor}) :
    (F.targetEquiv r).anchor = r.val ≫ D.s :=
  F.anchor_act r.val ((F.canAct_iff _).mpr r.property)

#print axioms targetEquiv
#print axioms targetEquiv_anchor
end
end Bridge434.Cech.Datum.Frame
