import CechTwistFrame
import IntLocalRestrict
import FrameBaseChange

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Bridge434.Cech.Datum.Frame

set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]
  [Algebra K M] [IsGalois K M]

theorem intNecessaryFrame (hi : ∀ x : K, (algebraMap K M x : ℂ) = (x : ℂ))
    {p : Nat.Primes} (ι : qbar →+* Qpbar p)
    {b : Spec (CommRingCat.of K) ⟶ S}
    (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))
    (t : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = F.anchor})
    (g : localInertia K ι)
    (hf : ∀ hb, ((F.targetEquiv t).restrict (Spec.map (CommRingCat.ofHom (emb M ι))) rfl).restrict
      (Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom)) hb =
      (F.targetEquiv t).restrict (Spec.map (CommRingCat.ofHom (emb M ι))) rfl) :
    F.galoisTwist.move (intLocalRestrict K M hi ι g) t = t := by
  apply F.targetEquiv.injective
  rw [targetEquiv_move]
  obtain ⟨_, hsur, hflat⟩ := field_fpqc (emb M ι)
  have he : Spec.map (CommRingCat.ofHom (emb M ι)) ≫
      Spec.map (CommRingCat.ofHom (intLocalRestrict K M hi ι g).toRingHom) =
      Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (emb M ι)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    change emb M ι (intLocalRestrict K M hi ι g x) = g.val (emb M ι x)
    rw [emb_apply, intLocalRestrict_apply, resQ_apply, emb_apply]
  apply fixed_of_base_change (F.targetEquiv t) _ _ _ (galois_over (b := b) (intLocalRestrict K M hi ι g)) he
  exact hf _

#print axioms intNecessaryFrame
end Bridge434.Cech.Datum.Frame

