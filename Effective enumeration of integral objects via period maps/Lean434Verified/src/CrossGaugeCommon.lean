import CrossGaugeRefine
import GaloisMatchCocycle

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

variable {S A B T : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {b : B ⟶ S} [Etale b] [Surjective b] {e : Datum D b} {c : T ⟶ S}
  (a : A ⟶ S) [Etale a] [Surjective a] (G : e.Frame c)

theorem commonFrame_anchor : (commonFrame a G).anchor = G.anchor := by
  symm
  apply Datum.Frame.anchor_unique
  intro W g i h
  exact G.anchor_restrict g (i ≫ pullback.snd a b)
    (by rw [Category.assoc, ← pullback.condition, h])

theorem commonFrame_transition (k : T ⟶ T) (hk : k ≫ c = c) :
    (commonFrame a G).transition k hk = G.transition k hk := by
  apply (((commonFrame a G).restrict k hk).principal (commonFrame a G)).unique
    ((commonFrame a G).transition_spec k hk)
  have hh : (commonFrame a G).CanAct (G.transition k hk) := by
    rw [Datum.Frame.canAct_iff, G.transition_t, commonFrame_anchor]
  refine ⟨hh, ?_⟩
  obtain ⟨h, he⟩ := G.transition_spec k hk
  refine Eq.trans ?_ ((congrArg (fun H : e.Frame c => commonFrame a H) he).trans ?_)
  · apply Datum.Frame.ext
    intro W g i hi
    rfl
  · apply Datum.Frame.ext
    intro W g i hi
    rfl

#print axioms commonFrame_anchor
#print axioms commonFrame_transition
end
end Bridge434.Cech
