import CrossGaugeIso
import CrossGaugeGeneric

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

variable {S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {b : B ⟶ S} [Etale b] [Surjective b]
  {d : Datum D a} {e : Datum D b} {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))
  (G : e.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))
  (ha : F.anchor = G.anchor)

theorem cross_square_of_val (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj)
    (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (hr : ∀ {W : Scheme.{0}} (g : W ⟶ Spec (CommRingCat.of M)) (i : W ⟶ pullback a b)
      (hi : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = i ≫ pullback.fst a b ≫ a),
      i ≫ r = crossVal F G ha g (i ≫ pullback.fst a b) (i ≫ pullback.snd a b)
        (by rw [Category.assoc, hi]) (by rw [Category.assoc, ← pullback.condition, hi]))
    {W : Scheme.{0}} (g : W ⟶ Spec (CommRingCat.of M)) (i j : W ⟶ pullback a b)
    (hi : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = i ≫ pullback.fst a b ≫ a)
    (hj : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = j ≫ pullback.fst a b ≫ a) :
    CrossSquare d e r hs ht i j (hi.symm.trans hj) := by
  have ui := hi.trans (Category.assoc i (pullback.fst a b) a).symm
  have uj := hj.trans (Category.assoc j (pullback.fst a b) a).symm
  have vi : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f =
      (i ≫ pullback.snd a b) ≫ b := by rw [Category.assoc, ← pullback.condition, hi]
  have vj : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f =
      (j ≫ pullback.snd a b) ≫ b := by rw [Category.assoc, ← pullback.condition, hj]
  unfold CrossSquare CrossLeft CrossRight
  refine Eq.trans ?_ ((crossRatio_right (D := D) (F.val g _ ui) (G.val g _ vi)
    (d.transport _ _ (ui.symm.trans uj)) (e.transport _ _ (vi.symm.trans vj))
    (by rw [← F.anchor_restrict, ← G.anchor_restrict, ha])
    (by rw [F.target, d.transport_s]) (by rw [G.target, e.transport_s])).trans ?_)
  · apply Datum.join_congr (D := D) rfl
    refine (hr g j hj).trans ?_
    unfold crossVal crossRatio
    apply Datum.join_congr (D := D)
    · exact congrArg (fun l => l ≫ D.inv) (F.changeLift g _ _ ui uj).symm
    · exact (G.changeLift g _ _ vi vj).symm
  · exact Datum.join_congr (D := D) (hr g i hi).symm rfl

#print axioms cross_square_of_val
end Bridge434.Cech
