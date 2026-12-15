import OrbitChartFrame
import OrbitChartFirst

open AlgebraicGeometry CategoryTheory Bridge434.Cech
namespace OrbitChart
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {W S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a} {c : W ⟶ S}
  {b : B ⟶ S} [Etale b] [Surjective b] {e : Datum D b}
  {n m : ℕ} (z : Fin n → (W ⟶ D.U)) (g : Fin m ≃ Subtype (First (D := D) z))

theorem same_index {i j : Fin m} (F : d.Frame c) (G : e.Frame c)
    (hF : F.anchor = z (g i).val) (hG : G.anchor = z (g j).val) (r : CrossIso d e) :
    i = j := by
  have h := rel_of_crossIso F G r
  rw [hF, hG] at h
  exact g.injective (Subtype.ext (first_eq (D := D) (g i).property (g j).property h))

theorem unique_anchor (F : d.Frame c) (h : ∃ i, F.anchor = z i) :
    ∃! i, ∃ G : d.Frame c, G.anchor = z (g i).val := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨j, ⟨hj, hr⟩, hu⟩ := unique_first (D := D) z t
  obtain ⟨i, hi⟩ := g.surjective ⟨j, hj⟩
  refine ⟨i, ?_, ?_⟩
  · dsimp only
    rw [hi]
    apply frame_of_rel F
    rw [ht]
    exact hr
  rintro k ⟨G, hG⟩
  obtain ⟨u, ⟨ha, he⟩, _⟩ := G.principal F
  have hs : u ≫ D.s = z (g k).val := by rw [← F.anchor_act u ha, he, hG]
  have hrel : Rel (D := D) (z (g k).val) (z t) :=
    ⟨u, hs, ((F.canAct_iff u).mp ha).trans ht⟩
  apply g.injective
  rw [hi]
  exact Subtype.ext (hu _ ⟨(g k).property, hrel⟩)

#print axioms same_index
#print axioms unique_anchor
end OrbitChart
