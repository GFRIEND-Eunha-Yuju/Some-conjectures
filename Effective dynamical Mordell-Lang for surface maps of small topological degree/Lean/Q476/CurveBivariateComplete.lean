import Q476.CurveBivariateVerifier
import Q476.CurveBivariateTests
import Q476.CurveBivariateTransfer
import Q476.CurveBivariateNorthcott
import Q476.CurveExpansionCertificate
import Q476.CurveUnifiedComplete

namespace Q476.CurveBivariate

open Q476.Algo Q476.CurveGenericValues Q476.CurveTail Q476.CurveBranchSearch
open Filter AlgebraicCurve

universe u

variable {L : Type u} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

theorem complete (code : L → ℕ) (accurate : Accurate code)
    (descent : ∀ (charts : List (Fin d → PolyExpr (Fin d) L))
      (j : ℕ) (x : ℕ → NormalPoint L d),
      (∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n+1))) →
      ∃ K : IntermediateField ℚ L, FiniteDimensional ℚ K ∧ ∀ n i, (x n).val i ∈ K) :
    CurveUnified.OnProperEmbeddings (d := d) (verifier code accurate) := by
  intro C H charts j r surface g F field alg curve ess a E σ proper gen coords pull
  intro notWhole x inj first run
  obtain ⟨i,trans⟩ := CurveExpansion.exists_coordinate a gen
  obtain ⟨D,N,slope,p,q,den,ratio⟩ :=
    CurveExpansion.third_certificate σ proper (a i) trans
  obtain ⟨S,step,target⟩ :=
    tests g i p q notWhole (transfer g E σ pull i (a i) (coords i) p q den ratio)
  have inside (n : ℕ) : DNF.Holds C (x n).val := by
    induction n with
    | zero => exact first
    | succ n ih => exact g.into _ _ ih (run n)
  obtain ⟨K,finite,mem⟩ := descent charts j x run
  obtain ⟨n,high⟩ := high_tail code accurate E i (a i) trans (coords i) x inside inj
    K finite (fun m => mem m i) (cutoff code p q S)
  refine submitted code accurate charts j r C H (x 0) i p q S n ?_
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, seed_iff code charts j x run]
  exact ⟨⟨⟨slope, fun l _ => high (n+l) (Nat.le_add_right _ _)⟩, step⟩, target⟩

end Q476.CurveBivariate
