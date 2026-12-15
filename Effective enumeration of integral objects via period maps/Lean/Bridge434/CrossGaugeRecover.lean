import CrossGaugeTransfer
import GaloisMatchTransition

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {S A B T : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {b : B ⟶ S} [Etale b] [Surjective b]
  {d : Datum D a} {e : Datum D b} {c : T ⟶ S}
  (r : CrossIso d e) (F : d.Frame c)

theorem transferFrame_anchor : (transferFrame r F).anchor = F.anchor := by
  symm
  apply Datum.Frame.anchor_unique
  intro V g i h
  dsimp only [transferFrame]
  rw [Atlas.join_s]
  exact F.anchor_restrict _ _ _

theorem transferFrame_transition (k : T ⟶ T) (hk : k ≫ c = c) :
    (transferFrame r F).transition k hk = F.transition k hk := by
  let H := transferFrame r F
  apply ((H.restrict k hk).principal H).unique (H.transition_spec k hk)
  have hact : H.CanAct (F.transition k hk) :=
    (H.canAct_iff _).mpr ((F.transition_t k hk).trans (transferFrame_anchor r F).symm)
  refine ⟨hact, ?_⟩
  obtain ⟨hF, hFk⟩ := F.transition_spec k hk
  apply Datum.Frame.ext
  intro V g i h
  have hu := h.trans (Category.assoc i (pullback.fst a b) a).symm
  have eq := congrArg (fun U : d.Frame c => U.val g (i ≫ pullback.fst a b) hu) hFk
  dsimp only [Datum.Frame.act, Datum.Frame.restrict, H, transferFrame]
  refine (GroupoidLaws.assoc (D := D) (g ≫ F.transition k hk)
    (F.val g (i ≫ pullback.fst a b) hu) (i ≫ r.arrow)
    (hF g _ hu) (by rw [F.target, Category.assoc, Category.assoc, r.source])).symm.trans ?_
  exact Datum.join_congr (D := D) eq rfl

#print axioms transferFrame_transition
end
end Bridge434.Cech
