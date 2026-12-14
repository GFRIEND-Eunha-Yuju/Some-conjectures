import Q476.CurveReachable
import Q476.CurveEllipticSolver

/-! Transfer a height computation back from an extension-field model.
Only orbit values need to agree. No inverse to the geometric map is computed. -/

namespace Q476.CurveOrbitModel

open CurveReachable CurveModels

variable {X Y : Type*} [DecidableEq X] (u : X → X) (Q : X)

theorem trajectory (n : ℕ) :
    ((step u Q)^[n] (start u Q)).val = u^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' u n]
    exact congrArg u ih

theorem periodic_finite (period : u^[12] Q = Q) : Finite (Orbit u Q) := by
  have reduce : ∀ n, ∃ m < 12, u^[n] Q = u^[m] Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases small : n < 12
      · exact ⟨n, small, rfl⟩
      obtain ⟨m, hm, same⟩ := ih (n - 12) (by omega)
      refine ⟨m, hm, ?_⟩
      calc
        u^[n] Q = u^[n - 12 + 12] Q := by rw [Nat.sub_add_cancel (by omega)]
        _ = u^[m] Q := by rw [Function.iterate_add_apply, period, same]
  apply Finite.of_surjective (fun i : Fin 12 =>
    (⟨u^[i.val] Q, i.val, rfl⟩ : Orbit u Q))
  intro z
  obtain ⟨n, hn⟩ := z.property
  obtain ⟨m, hm, same⟩ := reduce n
  exact ⟨⟨m, hm⟩, Subtype.ext (same.symm.trans hn)⟩

def periodic (hit : Orbit u Q → Bool) (period : u^[12] Q = Q) :
    Model (step u Q) (start u Q) hit := by
  have : Finite (Orbit u Q) := periodic_finite u Q period
  exact .finite Set.univ Set.finite_univ (Set.mem_univ _) (fun _ _ => Set.mem_univ _)

/-- Distinct orbit points must have distinct images, including through
multiple visits to the same point. This is the only injectivity needed. -/
theorem orbitEvidence (hit : Orbit u Q → Bool) (y : ℕ → Y)
    (same : ∀ m n, y m = y n ↔ u^[m] Q = u^[n] Q)
    (test : Y → Bool)
    (compatible : ∀ n, hit ((step u Q)^[n] (start u Q)) = true → test (y n) = true)
    (above : ℕ → Bool) (evidence : HeightEvidence y test above) :
    HeightEvidence (fun n => (step u Q)^[n] (start u Q)) hit above := by
  let projection := fun z : Orbit u Q => y (index u Q z)
  have inject : Function.Injective projection := by
    intro a b h
    apply Subtype.ext
    exact (index_spec u Q a).symm.trans
      (((same _ _).mp h).trans (index_spec u Q b))
  have eq (n : ℕ) : projection ((step u Q)^[n] (start u Q)) = y n :=
    (same _ _).mpr ((index_spec u Q _).trans (trajectory u Q n))
  obtain ⟨h, C, T, low, bound, compareHeight, threshold, growth⟩ := evidence
  refine ⟨fun z => h (projection z), C, T, fun B => (low B).preimage inject.injOn,
    ?_, ?_, threshold, ?_⟩
  · intro n yes
    simpa only [eq] using bound n (compatible n yes)
  · intro n
    simpa only [eq] using compareHeight n
  · simpa only [eq] using growth

open WeierstrassCurve

def translate {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W : Affine K} [W.IsElliptic] [DecidableEq W.Point]
    (hit : Orbit u Q → Bool) (P T : W.Point) (targets : Finset W.Point)
    (same : ∀ m n : ℕ, P + m • T = P + n • T ↔ u^[m] Q = u^[n] Q)
    (matchesTarget : ∀ n : ℕ, hit ((step u Q)^[n] (start u Q)) = true →
      P + n • T ∈ targets)
    (code : W.Point → ℕ) (accurate : CurveEllipticSolver.Accurate code)
    (B : ℕ) (bound : CurveParallelogram.error W ≤ (B : ℝ) * Real.log 2) :
    Model (step u Q) (start u Q) hit := by
  exact .height (CurveEllipticSolver.test code B P T targets)
    (orbitEvidence u Q hit (fun n => P + n • T) same
      (fun z => decide (z ∈ targets)) (fun n h => decide_eq_true (matchesTarget n h)) _
      (CurveEllipticSolver.evidence code accurate B bound P T targets))

end Q476.CurveOrbitModel
