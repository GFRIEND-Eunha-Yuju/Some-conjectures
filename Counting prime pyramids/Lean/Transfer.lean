import Growth
import HamiltonAbs
import ShePort

open Filter PrimeRows Real Asymptotics Topology
namespace Q404
theorem absProof : AbsStatement := @hamiltonAbs

/-- The cut estimate for the full prime-sum graph suffices for the second-order expansion. -/
theorem expansion_of_cut (h : PortCut) :
    Expansion Guy.A ∧ ∀ᶠ n in atTop, 0 < Guy.A n :=
  growth_of_expansion absProof (she_suffix_of_port h)

#print axioms expansion_of_cut
#print axioms Guy.upper_sharp
end Q404

