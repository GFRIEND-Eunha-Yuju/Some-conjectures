import Q476.CurveGenericIterate
import Q476.CurveTail
import Q476.AlgoReturnFinite

/-! Extending the legal return across the finite undefined set. -/

namespace Q476.CurveGenericValues

open Q476.Algo Q476.CurveTail Filter

variable {L F : Type*} [Field L] [Field F] [Algebra L F] [DecidableEq L] {d : ℕ}
  {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

def returned (g : ReturnGeometry C H charts j r surface) (P : Points C) : Points C :=
  match h : partialIterate (projectiveStep charts) j P.val with
  | none => P
  | some Q => ⟨Q, g.into _ _ P.property h⟩

theorem returned_eq (g : ReturnGeometry C H charts j r surface) (P Q : Points C)
    (run : partialIterate (projectiveStep charts) j P.val = some Q.val) :
    returned g P = Q := by
  unfold returned
  split
  · rename_i h
    rw [run] at h
    contradiction
  · rename_i p h
    exact Subtype.ext (Option.some.inj (h.symm.trans run))

theorem returned_fibers (g : ReturnGeometry C H charts j r surface)
    (Q : Points C) : Set.Finite {P | returned g P = Q} := by
  have small := (g.undefined_finite.union (g.return_preimage Q.val)).preimage
    (f := fun P : Points C => P.val) Subtype.val_injective.injOn
  apply small.subset
  intro P eq
  cases h : partialIterate (projectiveStep charts) j P.val with
  | none => exact Or.inl ⟨P.property,h⟩
  | some p =>
    have same : returned g P = (⟨p, g.into _ _ P.property h⟩ : Points C) :=
      returned_eq g _ _ h
    have ep : p = Q.val := congrArg Subtype.val (same.symm.trans eq)
    exact Or.inr ⟨P.property, h.trans (congrArg some ep)⟩

theorem eventually_legal (g : ReturnGeometry C H charts j r surface) :
    ∀ᶠ P : Points C in cofinite,
      partialIterate (projectiveStep charts) j P.val = some (returned g P).val := by
  have small := g.undefined_finite.preimage
    (f := fun P : Points C => P.val) Subtype.val_injective.injOn
  change Set.Finite {P : Points C |
    ¬ partialIterate (projectiveStep charts) j P.val = some (returned g P).val}
  apply small.subset
  intro P h
  cases eq : partialIterate (projectiveStep charts) j P.val with
  | none => exact ⟨P.property,eq⟩
  | some p =>
    have same : returned g P = (⟨p, g.into _ _ P.property eq⟩ : Points C) :=
      returned_eq g _ _ eq
    exact (h (by rw [same]; exact eq)).elim

theorem returned_coords (g : ReturnGeometry C H charts j r surface)
    (E : Evaluation L F (Points C)) (a : Fin d → F)
    (coords : ∀ i, ∀ᶠ P : Points C in cofinite, P.val.val i = E.value (a i) P) :
    ∃ b : Fin d → F, ∀ i, ∀ᶠ P : Points C in cofinite,
      (returned g P).val.val i = E.value (b i) P := by
  obtain ⟨b,hb⟩ := E.chart_iterate charts (fun P => P.val) a coords j
  refine ⟨b, fun i => ?_⟩
  filter_upwards [hb, eventually_legal g] with P hP legal
  exact hP _ legal i

end Q476.CurveGenericValues
