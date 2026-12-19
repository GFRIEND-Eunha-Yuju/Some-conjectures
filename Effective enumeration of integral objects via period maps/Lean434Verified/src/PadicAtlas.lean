import EtaleAtlas
import ArrowInertia

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External

set_option synthInstance.maxSize 1500
set_option maxHeartbeats 1600000

theorem padic_atlas_lift (p : Nat.Primes) {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Etale f] [Surjective f] (y : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ Y) :
    ∃ x : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ X, x ≫ f = y := by
  letI : IsFractionRing (integers (Qpbar p)) (Qpbar p) :=
    (valuation_integers (K := Qpbar p)).isFractionRing
  letI : IsIntegrallyClosed (integers (Qpbar p)) :=
    (valuation_integers (K := Qpbar p)).isIntegrallyClosed
  exact etale_surjective_lift (K := Qpbar p) f y

#print axioms padic_atlas_lift
end Q478.External
