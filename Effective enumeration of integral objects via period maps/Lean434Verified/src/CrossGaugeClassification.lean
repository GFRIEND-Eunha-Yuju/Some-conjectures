import CrossGauge
import CrossGaugeCommon
import CrossGaugeRecover

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
open OAI.NumberTheory.Transcendence
variable {S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {b : B ⟶ S} [Etale b] [Surjective b]
  {d : Datum D a} {e : Datum D b}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))
  (G : e.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))

theorem gauge_of_crossIso (r : CrossIso d e) :
    ∃ h : Spec (CommRingCat.of M) ⟶ D.R, ∃ hs : h ≫ D.s = F.anchor,
      ∃ ht : h ≫ D.t = G.anchor, F.CrossGauge G h hs ht := by
  obtain ⟨h, hs, ht, hg⟩ := (transferFrame r F).exists_galoisGauge (commonFrame a G)
  refine ⟨h, hs.trans (transferFrame_anchor r F), ht.trans (commonFrame_anchor a G), ?_⟩
  intro σ
  refine Eq.trans ?_ ((hg σ).trans ?_)
  · exact Datum.join_congr (D := D) rfl
      (commonFrame_transition a G _ (Datum.Frame.galois_over (b := f) σ)).symm
  · exact Datum.join_congr (D := D)
      (transferFrame_transition r F _ (Datum.Frame.galois_over (b := f) σ)) rfl

theorem crossIso_iff_gauge [IsGalois K M] [QuasiCompact f] [QuasiSeparated f]
    (hf : IntegralLLP f) :
    Nonempty (CrossIso d e) ↔
      ∃ h : Spec (CommRingCat.of M) ⟶ D.R, ∃ hs : h ≫ D.s = F.anchor,
        ∃ ht : h ≫ D.t = G.anchor, F.CrossGauge G h hs ht := by
  constructor
  · rintro ⟨r⟩
    exact gauge_of_crossIso F G r
  · rintro ⟨h, hs, ht, hg⟩
    exact crossIso_of_gauge F G hf h hs ht hg

#print axioms gauge_of_crossIso
#print axioms crossIso_iff_gauge
end
end Bridge434.Cech
