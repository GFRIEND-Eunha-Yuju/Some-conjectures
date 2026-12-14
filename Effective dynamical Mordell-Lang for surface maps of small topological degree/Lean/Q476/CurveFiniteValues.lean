import Q476.CurveAffineProjection
import Q476.CurveProjectedList

/-! The projected points need only be represented over a number field at the
starting point and the finitely many targets. The ambient field and the
geometric semiconjugacy do not occur in the executable data. -/

namespace Q476.CurveFiniteValues

open Q476.Algo

variable {X k K : Type*} [DecidableEq X] [Field k] [DecidableEq k] [NumberField k] [Field K]

def solve (u : X → X) (Q : X) (targets : Finset X) (w : X → Option k)
    (a b : k) (ha : a ≠ 0) (coordinate : k →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (code : kˣ → ℕ) (accurate : CurveHeightCompare.Accurate code)
    (geometry : ∃ (ι : k →+* K) (v : X → Option K),
      (∀ z, Set.Finite {P | v P = z}) ∧
      (∀ P, v (u P) = Option.map (fun y => ι a * y + ι b) (v P)) ∧
      Option.map ι (w Q) = v Q ∧ ∀ P ∈ targets, Option.map ι (w P) = v P) :
    {l : List (ℕ × ℕ) // ∀ n, Covers l n ↔ u^[n] Q ∈ targets} := by
  let f := Option.map (fun y : k => a * y + b)
  let projected := CurveAffineProjection.solve f (w Q) (targets.image w)
    id a b ha (fun z => by simpa using Set.finite_singleton z) (fun _ => rfl)
    coordinate nonzero code accurate
  have certificate :
      (∀ n, u^[n] Q ∈ targets → Covers projected.val n) ∧
      ∃ T : Set X, T.Finite ∧ ∀ n, Covers projected.val n → u^[n] Q ∈ T := by
    obtain ⟨ι, v, fibers, step, start, values⟩ := geometry
    have inject : Function.Injective (Option.map ι) := by
      intro x y
      cases x <;> cases y <;> simp [ι.injective.eq_iff]
    have orbit (n : ℕ) : Option.map ι (f^[n] (w Q)) = v (u^[n] Q) := by
      induction n with
      | zero => exact start
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ← ih]
        cases f^[n] (w Q) <;> simp [f, map_mul, map_add]
    constructor
    · intro n hit
      apply (projected.property n).mpr
      exact Finset.mem_image.mpr ⟨_, hit, inject ((values _ hit).trans (orbit n).symm)⟩
    · refine ⟨⋃ P ∈ (targets : Set X), {R | v R = v P},
        targets.finite_toSet.biUnion (fun P _ => fibers (v P)), ?_⟩
      intro n hit
      obtain ⟨P, hP, eq⟩ := Finset.mem_image.mp ((projected.property n).mp hit)
      refine Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hP, ?_⟩⟩
      change v (u^[n] Q) = v P
      exact (orbit n).symm.trans ((congrArg (Option.map ι) eq.symm).trans (values P hP))
  exact CurveProjectedList.solve u Q targets projected.val certificate.1 certificate.2

end Q476.CurveFiniteValues
