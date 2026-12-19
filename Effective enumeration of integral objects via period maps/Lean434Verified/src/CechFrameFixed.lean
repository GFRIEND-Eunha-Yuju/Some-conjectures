import CechPointFixed
import FrameFixed
import EtaleAtlas

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open scoped Topology

namespace Bridge434.Cech.Datum.Frame
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1800

variable {S A : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  [GroupoidLaws D] [Etale a]

theorem frame_eventually (K : IntermediateField ℚ ℂ) [NumberField K] [Surjective a]
    (b : Spec (CommRingCat.of qbar) ⟶ S) (F : d.Frame b)
    (hb : ∀ᶠ σ : GK K in 𝓝 1, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ b = b) :
    ∀ᶠ σ : GK K in 𝓝 1, ∃ h : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ b = b,
      F.restrict (Spec.map (CommRingCat.ofHom σ.val.toRingHom)) h = F := by
  obtain ⟨z, rfl⟩ := Q478.External.etale_surjective_lift (K := qbar) a b
  have hz := gk_point_eventually K a z hb
  let r := F.val (𝟙 _) z (Category.id_comp _)
  have ht : r ≫ D.t = z ≫ d.obj := F.target _ _ _
  have hrt : ∀ᶠ σ : GK K in 𝓝 1,
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ r ≫ D.t = r ≫ D.t := by
    filter_upwards [hz] with σ hs
    rw [ht, ← Category.assoc, hs]
  have hr := gk_point_eventually K D.t r hrt
  filter_upwards [hz, hr, hb] with σ hs hu hv
  exact ⟨hv, fixed_of_arrow z F _ hs hu⟩

#print axioms frame_eventually
end Bridge434.Cech.Datum.Frame
