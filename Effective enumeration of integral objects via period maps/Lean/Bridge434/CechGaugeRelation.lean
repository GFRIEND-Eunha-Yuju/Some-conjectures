import CechGaugeLaws
import CechGaugeSymm

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Twist
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U}

theorem gauge_equivalence : Equivalence (Gauge : Twist K D x → Twist K D x → Prop) :=
  ⟨gauge_refl, Gauge.symm, Gauge.trans⟩

def gaugeSetoid : Setoid (Twist K D x) where
  r := Gauge
  iseqv := gauge_equivalence

#print axioms gauge_equivalence
end Bridge434.Cech.Twist
