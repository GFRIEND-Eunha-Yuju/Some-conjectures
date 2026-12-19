import SplitExtend
import RecoverSplit
import CechSplitCover
import IntNecessaryPass
import GaloisPairOpen
open AlgebraicGeometry CategoryTheory Limits NumberField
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

def Realized (f : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme) : Prop :=
  ∃ (W : Scheme.{0}) (a : W ⟶ (placeOpen K s).toScheme) (_ : Etale a) (_ : Surjective a)
    (d : Datum D a) (F : d.Frame (affineMap K M ≫ f)),
      F.anchor = x ∧ ∀ σ, F.galoisArrow σ = c.arrow σ

include hi hx in
theorem realized_of_passes (f : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hf : f ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (hs : ∃ a ∈ s, a ≠ 0)
    (l : List A) (hl : Algebra.adjoin (𝓞 K) {a | a ∈ l} = ⊤)
    (h : c.Passes s r i.hom l) : c.Realized s f := by
  letI := c.indexAction r
  obtain ⟨W,a,obj,he,hsur,ho,z,hz,ht,eqv⟩ :=
    split_cover_of_sheets s c r (c.indexAction_apply r) i hi hx f hf hs l hl h
  obtain ⟨hllp,hqc,hqs⟩ := generic_open_properties (placeOpen K s) f hf
  obtain ⟨d,hd,ha⟩ := split_extend (D := D) (K := K) (M := M) (f := f) (a := a)
    z x ht c.arrow (fun σ => ⟨_,eqv σ⟩) hllp obj ho hz
  exact ⟨W,a,he,hsur,d,c.recover_split (f := f) d z ht (by rw [hd]; exact hz) ha
    (fun σ => ⟨_,eqv σ⟩)⟩

#print axioms realized_of_passes
end
end Bridge434.Cech.Twist
