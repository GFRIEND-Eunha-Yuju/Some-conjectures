import OAI.NumberTheory.Transcendence.Arith.Local.Defs
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem int_necessary_norm {p : ℕ} [Fact p.Prime]
    (M : IntermediateField ℚ ℂ) [NumberField M] (ι : qbar →+* Qpbar p)
    {X : Scheme.{0}} (u : Spec (CommRingCat.of M) ⟶ X)
    (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom (emb M ι)) ≫ u =
      Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z)
    {A : Type} [CommRing A] (i : X ⟶ Spec (CommRingCat.of A)) :
    ∀ a : A, ‖ι (inclQbar M ((Spec.preimage (u ≫ i)).hom a))‖ ≤ 1 := by
  intro a
  have he : Spec.preimage (u ≫ i) ≫ CommRingCat.ofHom (emb M ι) =
      Spec.preimage (z ≫ i) ≫
        CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p)) := by
    have hh := congrArg (fun f => f ≫ i) h
    simp only [Category.assoc] at hh
    simpa only [Spec.preimage_comp, Spec.preimage_map, Category.assoc] using
      congrArg Spec.preimage hh
  have ha : ι (inclQbar M ((Spec.preimage (u ≫ i)).hom a)) =
      ((Spec.preimage (z ≫ i)).hom a : Qpbar p) :=
    congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of (Qpbar p) => f.hom a) he
  rw [ha]
  exact ((Spec.preimage (z ≫ i)).hom a).property

#print axioms int_necessary_norm

end Q478.External
