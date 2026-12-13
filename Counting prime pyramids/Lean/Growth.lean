import Assemble
import UpperCuts
import JoinReserve

open Filter PrimeRows Real
namespace Q404

theorem growth_of_expansion (ha : AbsStatement) (hs : ∀ᶠ n in atTop, SuffixBound n) :
    Expansion Guy.A ∧ ∀ᶠ n in atTop, 0 < Guy.A n :=
  asymptotic_of_cuts ha (1/100) (1/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (cuts_reserve_of hs) (cuts_bulk hs)

#print axioms growth_of_expansion
end Q404
