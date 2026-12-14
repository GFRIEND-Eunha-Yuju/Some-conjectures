import Q474.Decision.Simple
import Q474.Decision.LocalData
import Q474.Decision.Expansion
import Q474.Decision.Progressions
import Q474.Decision.Computable

namespace Q474.Decision

variable {K ι ν : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (O : ν → Subring K) (d : ∀ v, O v)
    [∀ v, Fintype (O v ⧸ Ideal.span {d v})]
    [∀ v, DecidableEq (O v ⧸ Ideal.span {d v})]
    (coeff : ∀ v, ι → List (O v)) (base : ∀ v, ι → O v)

/-- The finite coefficient checks at the tested places imply the clearing
    identities. At other places integrality of the original lists suffices. -/
theorem quotientTable_exact (places : List ν) (bound : ℕ) (nonzero : ℕ → Bool)
    (S : Set ν) (F G : ℕ → K) (cs : ι → List K) (b : ι → K)
    (identity : ∀ n, F n = G n * expSum cs b n)
    (htest : ∀ n, nonzero n = true ↔ G n ≠ 0)
    (hG : ∀ n, bound < n → G n ≠ 0)
    (hout : ∀ v ∈ places, v ∉ S)
    (hd : ∀ v ∈ places, d v ≠ 0)
    (ha : ∀ v ∈ places, ∀ i, (coeff v i).map (O v).subtype =
      (cs i).map (fun c => (O v).subtype (d v) * c))
    (hu : ∀ v ∈ places, ∀ i, (O v).subtype (base v i) = b i)
    (hcoeff : ∀ v, v ∉ S → v ∉ places → ∀ i, ∀ c ∈ cs i, c ∈ O v)
    (hbase : ∀ v, v ∉ S → v ∉ places → ∀ i, b i ∈ O v)
    (n : ℕ) :
    (simpleTable O d coeff base places bound nonzero).accept n = true ↔
      G n ≠ 0 ∧ ∀ v, v ∉ S → F n / G n ∈ O v :=
  simpleTable_exact O d coeff base places bound nonzero S F G (expSum cs b)
    identity htest hG hout hd
    (fun v hv => cleared_terms (O v) (d v) (hd v hv) cs b (coeff v) (base v)
      (ha v hv) (hu v hv))
    (fun v hs hv => lift_integral_terms (O v) cs b (hcoeff v hs hv) (hbase v hs hv)) n

theorem quotientIdentity_expSum {Γ : Type*} [CommGroup Γ]
    (χ : Γ →* K) (F G H : MonoidAlgebra (Polynomial K) Γ) (he : F = G * H) (n : ℕ) :
    Q474.Arithmetic.recurrenceEval χ n F =
      Q474.Arithmetic.recurrenceEval χ n G *
      expSum (fun i : H.coeff.support =>
        coefficients (H.coeff i.val).coeff ((H.coeff i.val).natDegree + 1))
        (fun i => χ i.val) n := by
  rw [expSum_recurrenceEval, he, map_mul]

/-- A single table, its finite progression output, and a recursive test
    after the residue-class algorithms have been verified. -/
theorem merged_output {w : ℕ} (hw : 0 < w) {a : ℕ → PeriodicTable}
    (hp : ∀ r, r < w → 0 < (a r).period) {hit : ℕ → Prop}
    (hs : ∀ r, r < w → ∀ m, (a r).accept m = true ↔ hit (w * m + r)) :
    PrimrecPred hit ∧
      ∀ n, hit n ↔ n ∈ (mergeClasses w a).initialHits ∨
        ∃ r ∈ (mergeClasses w a).starts, ∃ k : ℕ, n = r + (mergeClasses w a).period * k := by
  have he := mergeClasses_iff hw hp hs
  refine ⟨(mergeClasses w a).accept_primrec.of_eq he, fun n => ?_⟩
  exact (he n).symm.trans
    ((mergeClasses w a).progressions (Nat.mul_pos hw (commonPeriod_pos hp)) n)

end Q474.Decision
