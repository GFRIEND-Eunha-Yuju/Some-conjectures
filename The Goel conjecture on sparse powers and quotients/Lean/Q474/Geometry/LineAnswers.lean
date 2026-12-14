import Q474.Geometry.SectionSemi
import Q474.Geometry.PolynomialAnswers

namespace Q474.Geometry
open Q474.Arithmetic Q474.Arithmetic.StackField

theorem prime_open_of_line (test : LineSemi) : EffectivePrimeOpen :=
  polynomial_prime_open (finite_height_semi test section_semi)

theorem answers_of_line_graph (test : LineSemi) (graph : EffectivePatchGraph) :
    OriginalAnswers :=
  original_answers (prime_open_of_line test) graph

end Q474.Geometry
