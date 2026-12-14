import Q476.CurveGenericReturn
import Q476.CurveGenericPeriodic
import Q476.CurveEvaluationPullback
import Q476.ClosureGenericPoint
import Q476.AlgoReturnSelected

/-! The geometric branch determines its function field, evaluation and return
endomorphism. These objects enter only the termination proof. -/

namespace Q476.CurveGenericValues

open Q476.Algo Q476.CurveTail Q476.CurveBranchSearch Filter AlgebraicCurve

universe u

variable {L : Type u} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] {d : ℕ}
  {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

def OnFields (v : Verifier L d) (g : ReturnGeometry C H charts j r surface) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra L F] [IsCurveOver L F] [Algebra.EssFiniteType L F]
    (a : Fin d → F) (E : Evaluation L F (Points C)) (σ : F →ₐ[L] F),
    IntermediateField.adjoin L (Set.range a) = ⊤ →
    (∀ i, ∀ᶠ P : Points C in cofinite, P.val.val i = E.value (a i) P) →
    (∀ t, ∀ᶠ P in cofinite, E.value t (returned g P) = E.value (σ t) P) →
    v.Complete charts j r C H

theorem complete_of_field (v : Verifier L d) (g : ReturnGeometry C H charts j r surface)
    (solve : OnFields v g) : v.Complete charts j r C H := by
  intro notWhole x inj first run
  have inside (n : ℕ) : DNF.Holds C (x n).val := by
    induction n with
    | zero => exact first
    | succ n ih => exact g.into _ _ ih (run n)
  letI : Infinite (Points C) := Infinite.of_injective
    (fun n => (⟨x n, inside n⟩ : Points C)) (fun _ _ h => inj (congrArg Subtype.val h))
  obtain ⟨F, field, alg, a, ess, curve, gen, zero⟩ := g.genericPoint
  letI : Field F := field
  letI : Algebra L F := alg
  letI : IsCurveOver L F := curve
  letI : Algebra.EssFiniteType L F := ess
  obtain ⟨E,coords⟩ := CurveEvaluation.exists_evaluation a
    (fun P : Points C => P.val.val) gen zero
  obtain ⟨b,along⟩ := returned_coords g E a coords
  obtain ⟨σ,pull⟩ := CurveEvaluation.exists_pullback E (returned g) (returned_fibers g)
    a (fun P : Points C => P.val.val) gen coords b along
  exact solve F a E σ gen coords pull notWhole x inj first run

theorem compatible_of_pull {F : Type*} [Field F] [Algebra L F]
    (g : ReturnGeometry C H charts j r surface) (E : Evaluation L F (Points C))
    (σ : F ≃ₐ[L] F)
    (pull : ∀ t, ∀ᶠ P in cofinite, E.value t (returned g P) = E.value (σ t) P) :
    Compatible E σ charts j := by
  intro t
  filter_upwards [pull t] with P h
  intro Q run
  rw [← returned_eq g P Q run]
  exact h

end Q476.CurveGenericValues
