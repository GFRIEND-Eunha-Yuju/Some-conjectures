import GaloisMatchGauge
import GaloisMatchGaugePair
import GaloisMatchGaugeField
import GaloisMatchDiag

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency false

variable {S A W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {b : Spec (CommRingCat.of K) ⟶ S}
  (F G : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))
  (h : Spec (CommRingCat.of M) ⟶ D.R)
  (hs : h ≫ D.s = F.anchor) (ht : h ≫ D.t = G.anchor)

def LiftGauge (i j : W ⟶ Spec (CommRingCat.of M))
    (e : j ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b =
      i ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b) : Prop :=
  D.join (j ≫ h) (G.pairArrow i j e)
    (by rw [Category.assoc, ht, G.pairArrow_s]) =
  D.join (F.pairArrow i j e) (i ≫ h)
    (by rw [F.pairArrow_t, Category.assoc, hs])

theorem gauge_comp (hg : F.GaloisGauge G h hs ht)
    (i : W ⟶ Spec (CommRingCat.of M)) (σ : M ≃ₐ[K] M) :
    F.LiftGauge G h hs ht i (i ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
      (by rw [Category.assoc, galois_over (b := b) σ]) := by
  have he := congrArg (fun r => i ≫ r) (hg σ)
  rw [D.pre_join, D.pre_join] at he
  unfold LiftGauge
  refine Eq.trans ?_ (he.trans ?_)
  · apply join_congr (D := D)
    · exact Category.assoc _ _ _
    · exact G.pairArrow_comp i _ (galois_over (b := b) σ)
  · apply join_congr (D := D)
    · exact (F.pairArrow_comp i _ (galois_over (b := b) σ)).symm
    · rfl

theorem gauge_field [IsGalois K M] (hg : F.GaloisGauge G h hs ht)
    {Ω : Type} [Field Ω] (i j : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of M))
    (e : i ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap K M))) :
    F.LiftGauge G h hs ht i j (by rw [← Category.assoc, ← e, Category.assoc]) := by
  obtain ⟨σ, rfl⟩ := galois_lifts i j e
  exact F.gauge_comp G h hs ht hg i σ

theorem gauge_lifts [IsGalois K M] (hg : F.GaloisGauge G h hs ht)
    (i j : W ⟶ Spec (CommRingCat.of M))
    (e : i ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap K M))) :
    F.LiftGauge G h hs ht i j (by rw [← Category.assoc, ← e, Category.assoc]) := by
  unfold LiftGauge
  apply Q478.GaloisMatch.eq_of_fromSpecResidueField _ _ D.t
  · rw [Atlas.join_t, Atlas.join_t, G.pairArrow_t, Category.assoc, ht]
  intro w
  let r := W.fromSpecResidueField w
  have he := F.gauge_field G h hs ht hg (r ≫ i) (r ≫ j)
    (by rw [Category.assoc, Category.assoc, e])
  unfold LiftGauge at he
  rw [D.pre_join, D.pre_join]
  refine Eq.trans ?_ (he.trans ?_)
  · apply join_congr (D := D)
    · exact (Category.assoc _ _ _).symm
    · exact G.pairArrow_pull i j (by rw [← Category.assoc, ← e, Category.assoc]) r
  · apply join_congr (D := D)
    · exact (F.pairArrow_pull i j (by rw [← Category.assoc, ← e, Category.assoc]) r).symm
    · exact Category.assoc _ _ _

#print axioms gauge_lifts
end
end Bridge434.Cech.Datum.Frame

