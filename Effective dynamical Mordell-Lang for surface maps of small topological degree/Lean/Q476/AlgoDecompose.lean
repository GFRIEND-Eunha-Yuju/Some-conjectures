import Q476.AlgoRecover
import Q476.AlgoSampleProducts
import Q476.AlgoOpenSupports
import Q476.AlgoMonomialBasis
import Q476.AlgoIsolationBasis

/-! Component equations from the input locus and a single integer bound.
Neither an enumeration of the components nor their points is used at runtime. -/

namespace Q476.Algo

open scoped Q476.Algo.Zariski
open SampleOracle

variable {K : Type*} [Field K] [DecidableEq K] [Encodable K] [CharZero K] [IsAlgClosed K]
  {d n : ℕ}

def decompose (F : DNF (Fin d) K)
    (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0)
    (N : ℕ) : List (DNF (Fin d) K) :=
  let B := monomialBasis (K := K) d N
  recoverComponents (normalSample F (products B) normal) B

theorem decompose_correct (F : DNF (Fin d) K)
    (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0)
    (N : ℕ) (part : Fin n → Set (NormalPoint K d))
    (cover : ∀ y : NormalPoint K d, DNF.Holds F y.val ↔ ∃ c, y ∈ part c)
    (irred : ∀ c, IsPreirreducible (part c))
    (irredundant : ∀ c, ∃ y ∈ part c, ∀ b, b ≠ c → y ∉ part b)
    (D : Fin n → ℕ)
    (separate : ∀ b y, y ∉ part b → ∃ p : MvPolynomial (Fin d) K, ∃ m ≤ D b,
      p.IsHomogeneous m ∧ MvPolynomial.eval y.val p ≠ 0 ∧
        ∀ x ∈ part b, MvPolynomial.eval x.val p = 0)
    (hN : (∑ b, D b) ≤ N) :
    (∀ G ∈ decompose F normal N,
      ∃ c, ∀ x : NormalPoint K d, DNF.Holds G x.val ↔ x ∈ part c) ∧
    (∀ c, ∃ G ∈ decompose F normal N,
      ∀ x : NormalPoint K d, DNF.Holds G x.val ↔ x ∈ part c) := by
  let B := monomialBasis (K := K) d N
  have hom := monomialBasis_homogeneous (K := K) d N
  have spans := monomialBasis_spans (K := K) d N
  let traces := SampleOracle.model F B normal part cover
    (supports_irreducible B ⟨N, hom⟩ part irred)
    (supports_isolate B N spans part D separate irredundant hN)
    (supports_separate B N spans part D separate hN)
  exact recoverComponents_spec traces B (fun _ _ => Iff.rfl)

end Q476.Algo
