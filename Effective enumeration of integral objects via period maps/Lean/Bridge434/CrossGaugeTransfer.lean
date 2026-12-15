import CrossGaugeRefine
import CrossGaugeIso

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

variable {S A B T : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} {b : B ⟶ S} {d : Datum D a} {e : Datum D b} {c : T ⟶ S}

def transferFrame (r : CrossIso d e) (F : d.Frame c) : (commonDatum e a).Frame c where
  val g i h := D.join (F.val g (i ≫ pullback.fst a b) (by rw [Category.assoc, h]))
    (i ≫ r.arrow) (by rw [F.target, Category.assoc, Category.assoc, r.source])
  target g i h := by
    rw [Atlas.join_t, Category.assoc, r.target] <;> rfl
  natural k g i h := by
    rw [D.pre_join]
    apply Datum.join_congr (D := D)
    · rw [F.natural]
      congr 1 <;> exact (Category.assoc k i (pullback.fst a b)).symm
    · exact (Category.assoc k i r.arrow).symm
  changeLift g i j hi hj := by
    have ui := hi.trans (Category.assoc i (pullback.fst a b) a).symm
    have uj := hj.trans (Category.assoc j (pullback.fst a b) a).symm
    refine (GroupoidLaws.assoc (D := D) (F.val g _ ui) (i ≫ r.arrow)
      ((commonDatum e a).transport i j (hi.symm.trans hj))
      (by rw [F.target, Category.assoc, Category.assoc, r.source])
      (by rw [Datum.transport_s, Category.assoc, r.target] <;> rfl)).trans ?_
    refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D) (F.val g _ ui)
      (d.transport _ _ (ui.symm.trans uj)) (j ≫ r.arrow)
      (by rw [F.target, d.transport_s])
      (by rw [d.transport_t, Category.assoc, Category.assoc, r.source])).symm.trans
        (Datum.join_congr (D := D) (F.changeLift g _ _ ui uj) rfl))
    apply Datum.join_congr (D := D) rfl
    have square := r.natural i j (hi.symm.trans hj)
    unfold CrossSquare at square
    refine Eq.trans ?_ square.symm
    unfold CrossRight
    exact Datum.join_congr (D := D) rfl (commonDatum_transport e a i j (hi.symm.trans hj))

#print axioms transferFrame
end
end Bridge434.Cech
