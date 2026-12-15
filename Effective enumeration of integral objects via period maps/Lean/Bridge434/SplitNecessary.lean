import SplitRealize
import IntNecessary
import TwistDecode
import RecoverSplit
import CechSplitCover
import IntNecessaryPass
import GaloisPairOpen
open AlgebraicGeometry CategoryTheory Limits NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]
  [Algebra K M] [IsGalois K M] (s : List (𝓞 K))
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {B : Type}
  (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  {A : Type} [CommRing A] [Algebra (𝓞 K) A]
  (i : D.U ≅ Spec (CommRingCat.of A))
  (hi : i.hom ≫ affineMap (𝓞 K) A = D.p ≫ (placeOpen K s).ι)
  (hx : x ≫ D.p ≫ (placeOpen K s).ι = affineMap (𝓞 K) M)

theorem passes_of_realized (f : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hf : f ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    (hin : ∀ y : K, (algebraMap K M y : ℂ) = (y : ℂ))
    (h : ∀ u : Spec (CommRingCat.of qbar) ⟶ D.R,
      u ≫ D.t = Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ x →
      ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = x},
        Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ t.val = u)
    (l : List A) (hc : c.Realized s f) : c.Passes s r i.hom l := by
  obtain ⟨W,a,he,hs,d,F,ha,hg⟩ := hc
  subst x
  have hall : F.galoisTwist = c := twist_extensional (funext hg)
  rw [← hall]
  exact Datum.Frame.intNecessary_passes hin s hf F h r i.hom l

#print axioms passes_of_realized
end
end Bridge434.Cech.Twist
