import Transfer
import She

open Filter PrimeRows Real Asymptotics Topology
namespace Guy

theorem asymptotic : Expansion A ∧ ∀ᶠ n in atTop, 0 < A n :=
  Q404.growth_of_expansion Q404.absProof Q404.she_suffix_cut

theorem prime_pyramids :
    (fun n : ℕ => log (A n) - (n : ℝ) * (log n - log (log n) - 1 +
      (3/2 - 2 * log 2) / log n)) =O[atTop] (fun n : ℕ => (n : ℝ) / log n ^ 2) :=
  asymptotic.1

theorem root_asymptotic :
    (fun n : ℕ => (A n : ℝ) ^ (1 / (n : ℝ))) ~[atTop]
      (fun n => (n : ℝ) / (exp 1 * log n)) :=
  asymptotic.1.root asymptotic.2

theorem factorial_scale :
    Tendsto (fun n : ℕ => log (A n) / log n.factorial) atTop (𝓝 1) :=
  asymptotic.1.factorial

theorem superexponential :
    Tendsto (fun n : ℕ => (A n : ℝ) ^ (1 / (n : ℝ))) atTop atTop :=
  asymptotic.1.superexp asymptotic.2

#print axioms prime_pyramids
#print axioms root_asymptotic
#print axioms factorial_scale
#print axioms superexponential
end Guy
