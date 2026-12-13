import ShePort
import PrimeFactorOscillations.Helpers.HamiltonianPrimeCuts
namespace Q404
open Filter
theorem she_suffix_cut : ∀ᶠ n in atTop, SuffixBound n :=
  she_suffix_of_port PrimeFactorOscillations.LPF.hamiltonian_prime_cut_edge_count_uniform
#print axioms she_suffix_cut
end Q404
