import Q474.Geometry.PolynomialComplete
import Q474.Arithmetic.OriginalAnswers

namespace Q474.Geometry
open Q474.Arithmetic Q474.Arithmetic.StackField

theorem polynomial_prime_open (test : HeightSemi polynomialHeightCert) :
    EffectivePrimeOpen :=
  effective_prime_open_of_heights polynomialHeightCert polynomialHeight_sound
    polynomialHeight_complete test

theorem polynomial_answers (test : HeightSemi polynomialHeightCert)
    (graph : EffectivePatchGraph) : OriginalAnswers :=
  original_answers (polynomial_prime_open test) graph

end Q474.Geometry
