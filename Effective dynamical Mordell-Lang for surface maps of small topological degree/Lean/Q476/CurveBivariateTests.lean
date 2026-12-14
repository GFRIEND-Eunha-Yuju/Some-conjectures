import Q476.CurveBivariateCheck

/-! The finite list covers the failures of specialization and all points
with a legal path to the target in the designated residue class. -/

namespace Q476.CurveBivariate

open Q476.Algo Q476.CurveGenericValues Q476.CurveTail Filter

variable {L : Type*} [Field L] [DecidableEq L] {D N d : ℕ}
  {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

/-- A legal run agrees with every corresponding iterate of the total return. -/
theorem returned_value (g : ReturnGeometry C H charts j r surface)
    (P : Points C) (Q : NormalPoint L d) (k : ℕ)
    (run : partialIterate (projectiveStep charts) (j*k) P.val = some Q) :
    ((returned g)^[k] P).val = Q := by
  induction k generalizing Q with
  | zero => exact Option.some.inj run
  | succ k ih =>
    rw [Nat.mul_succ] at run
    obtain ⟨R, first, last⟩ := partialIterate_prefix _ _ Q (j*k) j run
    rw [← ih R first] at last
    rw [Function.iterate_succ_apply']
    let T : Points C := ⟨Q, g.into _ _ ((returned g)^[k] P).property last⟩
    exact congrArg (fun A : Points C => A.val) (returned_eq g _ T last)

variable [CharZero L] [Encodable L] [IsAlgClosed L]

theorem tests (g : ReturnGeometry C H charts j r surface)
    (i : Fin d) (p q : Table L D N)
    (notWhole : CurveRelation.whole charts r C H ≠ true)
    (valid : ∀ᶠ P : Points C in cofinite, Valid p q (P.val.val i)
      (((returned g)^[3] P).val.val i)) :
    ∃ S : List L, stepTest charts (j*3) C i p q S = true ∧
      targetTest charts r C H i S = true := by
  classical
  have bad : Set.Finite {P : Points C | ¬ Valid p q (P.val.val i)
      (((returned g)^[3] P).val.val i)} := valid
  have targets := (g.finite_target notWhole).preimage
    (f := fun P : Points C => P.val) Subtype.val_injective.injOn
  have finite := (bad.union targets).image (fun P : Points C => P.val.val i)
  refine ⟨finite.toFinset.toList, (stepTest_iff _ _ _ _ _ _ _).mpr ?_,
    (targetTest_iff _ _ _ _ _ _).mpr ?_⟩
  · intro x y hx run
    let P : Points C := ⟨x, hx⟩
    by_cases h : Valid p q (P.val.val i) (((returned g)^[3] P).val.val i)
    · rw [returned_value g P y 3 run] at h
      exact Or.inr h
    · exact Or.inl (Finset.mem_toList.mpr (finite.mem_toFinset.mpr ⟨P, Or.inl h, rfl⟩))
  · intro x y hx run hit
    exact Finset.mem_toList.mpr (finite.mem_toFinset.mpr
      ⟨⟨x,hx⟩, Or.inr ⟨hx, y, run, hit⟩, rfl⟩)

end Q476.CurveBivariate
