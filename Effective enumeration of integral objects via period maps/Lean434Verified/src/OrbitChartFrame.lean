import OrbitChartBase
import CrossGaugeCommon
import CrossGaugeRecover

open AlgebraicGeometry CategoryTheory Bridge434.Cech
namespace OrbitChart
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {W S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a} {c : W ⟶ S}
  {b : B ⟶ S} [Etale b] [Surjective b] {e : Datum D b}

theorem frame_of_rel (F : d.Frame c) {x : W ⟶ D.U}
    (h : Rel (D := D) x F.anchor) : ∃ G : d.Frame c, G.anchor = x := by
  obtain ⟨r, hs, ht⟩ := h
  have hr : F.CanAct r := (F.canAct_iff r).mpr ht
  exact ⟨F.act r hr, (F.anchor_act r hr).trans hs⟩

theorem rel_of_crossIso (F : d.Frame c) (G : e.Frame c) (r : CrossIso d e) :
    Rel (D := D) F.anchor G.anchor := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := (transferFrame r F).principal (commonFrame a G)
  refine ⟨u, ?_, ((commonFrame a G).canAct_iff u).mp hu |>.trans (commonFrame_anchor a G)⟩
  rw [← (commonFrame a G).anchor_act u hu, he, transferFrame_anchor]

#print axioms frame_of_rel
#print axioms rel_of_crossIso
end OrbitChart
