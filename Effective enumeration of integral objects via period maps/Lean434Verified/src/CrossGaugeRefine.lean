import CrossGaugeIso
import CechPrincipal
import CechEquivariant

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency false

variable {S A B T W : Scheme.{0}} {D : Atlas S} {b : B ⟶ S}

private def commonArrow (e : Datum D b) (a : A ⟶ S) :
    pair (pullback.fst a b ≫ a) ⟶ D.R :=
  e.transport (p1 (pullback.fst a b ≫ a) ≫ pullback.snd a b)
    (p2 (pullback.fst a b ≫ a) ≫ pullback.snd a b)
    (by rw [Category.assoc, Category.assoc, ← pullback.condition, p1_base])

private theorem commonArrow_pre (e : Datum D b) (a : A ⟶ S)
    (k : W ⟶ pair (pullback.fst a b ≫ a)) (i j : W ⟶ pullback a b)
    (hi : k ≫ p1 (pullback.fst a b ≫ a) = i)
    (hj : k ≫ p2 (pullback.fst a b ≫ a) = j)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) :
    k ≫ commonArrow e a = e.transport (i ≫ pullback.snd a b) (j ≫ pullback.snd a b)
      (by rw [Category.assoc, Category.assoc, ← pullback.condition, h]) := by
  unfold commonArrow
  rw [e.pre_transport]
  simp only [← Category.assoc, hi, hj]

def commonDatum (e : Datum D b) (a : A ⟶ S) : Datum D (pullback.fst a b ≫ a) where
  obj := pullback.snd a b ≫ e.obj
  over := by rw [Category.assoc, e.over, pullback.condition]
  arrow := commonArrow e a
  source := by rw [commonArrow, e.transport_s, Category.assoc]
  target := by rw [commonArrow, e.transport_t, Category.assoc]
  identity := by
    let q := pullback.fst a b ≫ a
    rw [commonArrow_pre e a (diag q) _ _ (diag_p1 q) (diag_p2 q) rfl]
    simp only [Category.id_comp, e.transport_refl, Category.assoc]
  cocycle := by
    let q := pullback.fst a b ≫ a
    have h12 := commonArrow_pre e a (p12 q) _ _ (p12_p1 q) (p12_p2 q)
      ((q1_base q).trans (q2_base q).symm)
    have h23 := commonArrow_pre e a (p23 q) _ _ (p23_p1 q) (p23_p2 q) (q2_base q)
    have h13 := commonArrow_pre e a (p13 q) _ _ (p13_p1 q) (p13_p2 q) (q1_base q)
    refine Eq.trans ?_ h13.symm
    refine Eq.trans ?_ (e.transport_comp (q1 q ≫ pullback.snd a b)
      (q2 q ≫ pullback.snd a b) (q3 q ≫ pullback.snd a b)
      (by rw [Category.assoc, Category.assoc, ← pullback.condition]
          exact (q1_base q).trans (q2_base q).symm)
      (by rw [Category.assoc, Category.assoc, ← pullback.condition]
          exact q2_base q))
    exact Datum.join_congr (D := D) h12 h23

theorem commonDatum_transport (e : Datum D b) (a : A ⟶ S) (i j : W ⟶ pullback a b)
    (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a) :
    (commonDatum e a).transport i j h =
      e.transport (i ≫ pullback.snd a b) (j ≫ pullback.snd a b)
        (by rw [Category.assoc, Category.assoc, ← pullback.condition, h]) :=
  commonArrow_pre e a (pullback.lift i j h) i j (pullback.lift_fst ..) (pullback.lift_snd ..) h

def commonFrame {e : Datum D b} (a : A ⟶ S) {c : T ⟶ S} (G : e.Frame c) :
    (commonDatum e a).Frame c where
  val g i h := G.val g (i ≫ pullback.snd a b)
    (by rw [Category.assoc, ← pullback.condition, h])
  target g i h := by
    rw [G.target]
    exact Category.assoc _ _ _
  natural k g i h := by
    rw [G.natural]
    simp only [Category.assoc]
  changeLift g i j h l := by
    refine Eq.trans ?_ (G.changeLift g (i ≫ pullback.snd a b) (j ≫ pullback.snd a b)
      (by rw [Category.assoc, ← pullback.condition, h])
      (by rw [Category.assoc, ← pullback.condition, l]))
    exact Datum.join_congr (D := D) rfl (commonDatum_transport e a i j (h.symm.trans l))

#print axioms commonDatum_transport
#print axioms commonFrame
end
end Bridge434.Cech

