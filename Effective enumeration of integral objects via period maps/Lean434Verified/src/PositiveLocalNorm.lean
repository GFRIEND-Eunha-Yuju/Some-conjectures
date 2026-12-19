import OAI.NumberTheory.Transcendence.Arith.Local.Defs
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local

open OAI.NumberTheory.Transcendence.Arith
namespace Q478.External

set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem positive_local_norm {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p)
    {X : Scheme.{0}} (u : Spec (CommRingCat.of qbar) ⟶ X)
    (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom ι) ≫ u =
      Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z)
    {A : Type} [CommRing A] (i : X ⟶ Spec (CommRingCat.of A)) :
    ∀ a : A, ‖ι ((Spec.preimage (u ≫ i)).hom a)‖ ≤ 1 := by
  intro a
  have he : Spec.preimage (u ≫ i) ≫ CommRingCat.ofHom ι =
      Spec.preimage (z ≫ i) ≫
        CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p)) := by
    have hh := congrArg (fun f => f ≫ i) h
    simp only [Category.assoc] at hh
    simpa only [Spec.preimage_comp, Spec.preimage_map, Category.assoc] using
      congrArg Spec.preimage hh
  have ha : ι ((Spec.preimage (u ≫ i)).hom a) =
      ((Spec.preimage (z ≫ i)).hom a : Qpbar p) :=
    congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of (Qpbar p) => f.hom a) he
  rw [ha]
  exact ((Spec.preimage (z ≫ i)).hom a).property

theorem positive_local_fixed {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) (g : GQp p)
    {X : Scheme.{0}} (u : Spec (CommRingCat.of qbar) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom (resQ ι g).toRingHom) ≫ u = u)
    {A : Type} [CommRing A] (i : X ⟶ Spec (CommRingCat.of A)) (a : A) :
    g (ι ((Spec.preimage (u ≫ i)).hom a)) = ι ((Spec.preimage (u ≫ i)).hom a) := by
  have he : Spec.preimage (u ≫ i) ≫ CommRingCat.ofHom (resQ ι g).toRingHom =
      Spec.preimage (u ≫ i) := by
    have hh := congrArg (fun f => f ≫ i) h
    simp only [Category.assoc] at hh
    simpa only [Spec.preimage_comp, Spec.preimage_map, Category.assoc] using
      congrArg Spec.preimage hh
  have ha : resQ ι g ((Spec.preimage (u ≫ i)).hom a) = (Spec.preimage (u ≫ i)).hom a :=
    congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of qbar => f.hom a) he
  exact (resQ_apply ι g _).symm.trans (congrArg ι ha)

#print axioms positive_local_norm
#print axioms positive_local_fixed
end Q478.External
