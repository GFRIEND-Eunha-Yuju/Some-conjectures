import IntNecessaryPass
import IntNecessarySurj
import IntNecessaryFrame
import IntNecessaryNorm
import IntNecessaryOver

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External

namespace Bridge434.Cech.Datum.Frame
noncomputable section
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]
  [Algebra K M] [IsGalois K M] (hi : ∀ y : K, (algebraMap K M y : ℂ) = (y : ℂ))
  (s : List (𝓞 K)) {Y : Scheme.{0}} {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {a : Y ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a] {d : Datum D a}
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))
  (h : ∀ u : Spec (CommRingCat.of qbar) ⟶ D.R,
    u ≫ D.t = Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ F.anchor →
    ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = F.anchor},
      Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ t.val = u)
  {B : Type} (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = F.anchor})
  {A : Type} [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A)) (l : List A)

include hi hb h in
theorem intNecessary_passes : F.galoisTwist.Passes s r i l := by
  apply Twist.passes_of_local s r i l hi
  intro p ι hv
  obtain ⟨G,z,hz,hG⟩ := intNecessary_over hi ι s d b hb hv
  obtain ⟨t,ht⟩ := int_necessary_surj F h ι G
  obtain ⟨j,rfl⟩ := r.surjective t
  refine ⟨j, ?_, ?_⟩
  · intro g
    apply intNecessaryFrame hi ι F (r j) g
    intro hy
    rw [ht]
    exact hG g hy
  · have he : Spec.map (CommRingCat.ofHom (emb M ι)) ≫ ((r j).val ≫ D.s) =
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z := by
      rw [← F.targetEquiv_anchor, ← (F.targetEquiv (r j)).anchor_pull
        (Spec.map (CommRingCat.ofHom (emb M ι))) rfl, ht, hz]
    intro u _
    unfold Twist.sourceCoord
    rw [← Category.assoc]
    exact int_necessary_norm M ι _ z he i u

#print axioms intNecessary_passes
end
end Bridge434.Cech.Datum.Frame
