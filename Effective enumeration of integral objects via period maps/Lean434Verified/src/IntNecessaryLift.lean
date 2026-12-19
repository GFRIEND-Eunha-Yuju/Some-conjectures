import CechPrincipal
import FramePadic

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open Q478.External

namespace Bridge434.Cech.Datum.Frame
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable {p : Nat.Primes} {S Y : Scheme.{0}}

theorem intNecessary_generic_fixed (g : GQp p)
    (u : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ S)
    (hu : Spec.map (CommRingCat.ofHom (inertiaMap g)) ≫ u = u) :
    Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ u =
      Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ u := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p)))
  have e : Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ j =
      j ≫ Spec.map (CommRingCat.ofHom (inertiaMap g)) := by
    dsimp only [j]
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) (inertiaMap_field g).symm
  change Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ j ≫ u = j ≫ u
  rw [← Category.assoc, e, Category.assoc, hu]

theorem intNecessary_lift (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) {D : Atlas S} [GroupoidLaws D]
    {a : Y ⟶ S} [Etale a] [Surjective a] (d : Datum D a)
    (u : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ S)
    (hu : ∀ g : localInertia K ι, Spec.map (CommRingCat.ofHom (inertiaMap g.val)) ≫ u = u) :
    ∃ z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ Y, z ≫ a = u ∧
      (∀ g : localInertia K ι, Spec.map (CommRingCat.ofHom (inertiaMap g.val)) ≫ z = z) ∧
      ∃ F : d.Frame (Spec.map (CommRingCat.ofHom
        (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ u),
        F.anchor = Spec.map (CommRingCat.ofHom
          (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z ≫ d.obj ∧
        ∀ g : localInertia K ι, F.restrict (Spec.map (CommRingCat.ofHom
          g.val.toRingEquiv.toRingHom)) (intNecessary_generic_fixed g.val u (hu g)) = F := by
  obtain ⟨z,hz⟩ := padic_atlas_lift p a u
  have hfix (g : localInertia K ι) :
      Spec.map (CommRingCat.ofHom (inertiaMap g.val)) ≫ z = z :=
    padic_chart_fixed g.val g.property.1 a z (by rw [hz, hu g])
  let j := Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p)))
  let F : d.Frame (j ≫ u) := d.canonicalFrame.restrict (j ≫ z) (by rw [Category.assoc, hz])
  have hs : F.anchor = j ≫ z ≫ d.obj := by
    apply Eq.symm
    apply F.anchor_unique
    intro W k x h
    dsimp only [F, restrict, Datum.canonicalFrame]
    simp only [d.transport_s, Category.assoc]
  refine ⟨z, hz, hfix, F, hs, fun g => ?_⟩
  exact padic_frame_fixed g.val g.property.1 (z ≫ d.obj)
    (by rw [← Category.assoc, hfix g]) F hs (intNecessary_generic_fixed g.val u (hu g))

#print axioms intNecessary_lift
end Bridge434.Cech.Datum.Frame
