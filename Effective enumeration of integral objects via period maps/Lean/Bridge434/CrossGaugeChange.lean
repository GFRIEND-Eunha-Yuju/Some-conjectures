import GaloisMatchGauge
import CechDivision

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency false

variable {S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {b : B ⟶ S} [Etale b] [Surjective b]
  {d : Datum D a} {e : Datum D b}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))
  (G : e.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))

def CrossGauge (h : Spec (CommRingCat.of M) ⟶ D.R)
    (hs : h ≫ D.s = F.anchor) (ht : h ≫ D.t = G.anchor) : Prop :=
  ∀ σ : M ≃ₐ[K] M,
    D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ h) (G.galoisArrow σ)
      (by rw [Category.assoc, ht, G.galoisArrow_s]) =
    D.join (F.galoisArrow σ) h (by rw [F.galoisArrow_t, hs])

theorem align_gauge (h : Spec (CommRingCat.of M) ⟶ D.R)
    (hs : h ≫ D.s = F.anchor) (ht : h ≫ D.t = G.anchor)
    (hg : F.CrossGauge G h hs ht) :
    ∃ H : e.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f),
      F.anchor = H.anchor ∧ ∀ σ : M ≃ₐ[K] M, F.galoisArrow σ = H.galoisArrow σ := by
  have hh : G.CanAct h := (G.canAct_iff h).mpr ht
  let H := G.act h hh
  have ha : h ≫ D.s = H.anchor := (G.anchor_act h hh).symm
  refine ⟨H, hs.symm.trans ha, ?_⟩
  intro σ
  have he := H.gauge_of_change G h hh rfl σ
  refine Eq.trans (join_divide (D := D) (F.galoisArrow σ) h
    (by rw [F.galoisArrow_t, hs])).symm ?_
  refine Eq.trans ?_ (join_divide (D := D) (H.galoisArrow σ) h
    (by rw [H.galoisArrow_t, ha]))
  exact Atlas.divide_congr (D := D) ((hg σ).symm.trans he) rfl

#print axioms align_gauge
end
end Bridge434.Cech.Datum.Frame
