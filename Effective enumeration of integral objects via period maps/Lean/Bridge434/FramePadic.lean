import FrameIntegralFixed
import PadicFixed

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Bridge434.Cech.Datum.Frame
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}

theorem padic_frame_fixed {p : Nat.Primes} (g : GQp p) (hg : g ∈ inertia p)
    (x : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U)
    (hx : Spec.map (CommRingCat.ofHom (inertiaMap g)) ≫ x = x)
    {b : Spec (CommRingCat.of (Qpbar p)) ⟶ S}
    (F : d.Frame b)
    (hs : F.anchor = Spec.map (CommRingCat.ofHom
      (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ x)
    (hb : Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ b = b) :
    F.restrict (Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)) hb = F := by
  letI : IsFractionRing (integers (Qpbar p)) (Qpbar p) :=
    (valuation_integers (K := Qpbar p)).isFractionRing
  obtain ⟨z,hz⟩ := padic_atlas_lift p a (x ≫ D.p)
  let j := Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p)))
  have he : b = (j ≫ z) ≫ a := by
    rw [Category.assoc, hz, ← Category.assoc, ← F.anchor_over, hs]
  subst b
  exact integral_frame_fixed x z hz.symm F hs (inertiaMap g) _ hx
    (inertiaMap_residue g hg) (inertiaMap_field g) hb

#print axioms padic_frame_fixed
end Bridge434.Cech.Datum.Frame
