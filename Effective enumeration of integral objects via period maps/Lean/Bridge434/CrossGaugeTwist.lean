import CrossGaugeClassification
import CechGauge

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

theorem crossIso_iff_twistGauge [IsGalois K M] [QuasiCompact f] [QuasiSeparated f]
    (hf : IntegralLLP f) {x : Spec (CommRingCat.of M) ⟶ D.U} (c c' : Twist K D x)
    (hF : F.anchor = x) (hG : G.anchor = x)
    (hFc : ∀ σ, F.galoisArrow σ = c.arrow σ) (hGc : ∀ σ, G.galoisArrow σ = c'.arrow σ) :
    Nonempty (CrossIso d e) ↔ c.Gauge c' := by
  rw [crossIso_iff_gauge F G hf]
  constructor
  · rintro ⟨h, hs, ht, hg⟩
    refine ⟨h, hs.trans hF, ht.trans hG, ?_⟩
    intro σ
    refine Eq.trans ?_ ((hg σ).trans ?_)
    · exact Datum.join_congr (D := D) rfl (hGc σ).symm
    · exact Datum.join_congr (D := D) (hFc σ) rfl
  · rintro ⟨h, hs, ht, hg⟩
    refine ⟨h, hs.trans hF.symm, ht.trans hG.symm, ?_⟩
    intro σ
    refine Eq.trans ?_ ((hg σ).trans ?_)
    · exact Datum.join_congr (D := D) rfl (hGc σ)
    · exact Datum.join_congr (D := D) (hFc σ).symm rfl

#print axioms crossIso_iff_twistGauge
end
end Bridge434.Cech
