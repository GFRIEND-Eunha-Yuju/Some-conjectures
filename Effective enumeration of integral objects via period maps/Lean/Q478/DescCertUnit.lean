import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Field.Defs

namespace Q478.Desc

theorem unit_certificate_iff {K σ ι : Type*} [Field K] [Fintype ι]
    (f : ι → MvPolynomial σ K) :
    (1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f) ↔
      ∃ h : ι → MvPolynomial σ K, ∑ i, h i * f i = 1 :=
  Ideal.mem_span_range_iff_exists_fun

end Q478.Desc
