import FrameBaseChange
import ArrowField
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open Q478.External
namespace Bridge434.Cech.Datum.Frame
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}

theorem inertia_frame_fixed {p : Nat.Primes} (ι : qbar →+* Qpbar p)
    (g : GQp p) (hg : g ∈ inertia p)
    (x : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U)
    (hx : Spec.map (CommRingCat.ofHom (inertiaMap g)) ≫ x = x)
    {b : Spec (CommRingCat.of qbar) ⟶ S} (F : d.Frame b)
    (hs : Spec.map (CommRingCat.ofHom ι) ≫ F.anchor =
      Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ x)
    (hb : Spec.map (CommRingCat.ofHom (resQ ι g).toRingHom) ≫ b = b) :
    F.restrict (Spec.map (CommRingCat.ofHom (resQ ι g).toRingHom)) hb = F := by
  obtain ⟨_, hsur, hflat⟩ := field_fpqc ι
  have he : Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (resQ ι g).toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ Spec.map (CommRingCat.ofHom ι) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) (comp_resQ ι g)
  apply fixed_of_base_change F _ _ _ hb he
  apply padic_frame_fixed g hg x hx
  rw [anchor_pull, hs]

#print axioms inertia_frame_fixed
end Bridge434.Cech.Datum.Frame

