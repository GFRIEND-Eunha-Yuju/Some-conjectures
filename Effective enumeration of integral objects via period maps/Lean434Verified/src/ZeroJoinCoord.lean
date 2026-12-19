import TwistEncode
import CechTwistSheets
import Mathlib.RingTheory.Extension.Presentation.Basic

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{0}} {A B C M : Type}
  [CommRing A] [CommRing B] [CommRing C] [CommRing M]
  (i : X ≅ Spec (CommRingCat.of A)) (j : Y ≅ Spec (CommRingCat.of B))
  (k : Z ≅ Spec (CommRingCat.of C))

def pull (f : X ⟶ Y) : B →+* A :=
  (Spec.preimage (i.inv ≫ f ≫ j.hom)).hom

def coord (a : Spec (CommRingCat.of M) ⟶ X) : A →+* M :=
  (Spec.preimage (a ≫ i.hom)).hom

theorem coord_spec (a : Spec (CommRingCat.of M) ⟶ X) :
    Spec.map (CommRingCat.ofHom (coord i a)) = a ≫ i.hom := Spec.map_preimage _

theorem pull_spec (f : X ⟶ Y) :
    Spec.map (CommRingCat.ofHom (pull i j f)) = i.inv ≫ f ≫ j.hom := Spec.map_preimage _

theorem ring_ext {f g : B →+* A}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g := by
  exact congrArg (fun t : CommRingCat.of B ⟶ CommRingCat.of A => t.hom)
    (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h))

theorem coord_inj : Function.Injective (coord (M := M) i) := by
  intro a b h
  apply (cancel_mono i.hom).mp
  rw [← coord_spec, ← coord_spec, h]

theorem coord_comp (a : Spec (CommRingCat.of M) ⟶ X) (f : X ⟶ Y) :
    coord j (a ≫ f) = (coord i a).comp (pull i j f) := by
  apply ring_ext
  change _ = Spec.map (CommRingCat.ofHom (pull i j f) ≫ CommRingCat.ofHom (coord i a))
  rw [Spec.map_comp, coord_spec, coord_spec, pull_spec]
  simp

theorem coord_pre (a : Spec (CommRingCat.of M) ⟶ X) (σ : M →+* M) :
    coord i (Spec.map (CommRingCat.ofHom σ) ≫ a) = σ.comp (coord i a) := by
  apply ring_ext
  change _ = Spec.map (CommRingCat.ofHom (coord i a) ≫ CommRingCat.ofHom σ)
  rw [Spec.map_comp, coord_spec, coord_spec, Category.assoc]

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull i k (f ≫ g) = (pull i j f).comp (pull j k g) := by
  apply ring_ext
  change _ = Spec.map (CommRingCat.ofHom (pull j k g) ≫ CommRingCat.ofHom (pull i j f))
  rw [Spec.map_comp, pull_spec, pull_spec, pull_spec]
  simp

end
end ZeroJoin
