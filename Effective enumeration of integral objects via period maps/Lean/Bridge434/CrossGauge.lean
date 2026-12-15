import CrossGaugeChange
import CrossGaugeExtend
import CrossGaugeArrow
import CrossGaugeSquare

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

theorem crossIso_of_gauge [IsGalois K M] [QuasiCompact f] [QuasiSeparated f]
    (hf : IntegralLLP f)
    (h : Spec (CommRingCat.of M) ⟶ D.R)
    (hs : h ≫ D.s = F.anchor) (ht : h ≫ D.t = G.anchor)
    (hg : F.CrossGauge G h hs ht) : Nonempty (CrossIso d e) := by
  obtain ⟨H, ha, he⟩ := F.align_gauge G h hs ht hg
  obtain ⟨r, hrs, hrt, hr⟩ := cross_arrow F H hf ha he
  apply crossIso_extend (M := M) hf r hrs hrt
  intro W g i j hi hj
  exact cross_square_of_val F H ha r hrs hrt hr g i j hi hj

#print axioms crossIso_of_gauge
end
end Bridge434.Cech
