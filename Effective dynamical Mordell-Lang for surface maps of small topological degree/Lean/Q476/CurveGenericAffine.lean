import Q476.CurveTailAffine
import Q476.CurveGenericValues
import Q476.CurveGenusZeroAut

/-! Transport an affine identity from the function field to the dense
open where all the coordinates and the return formula are defined. -/

namespace Q476.CurveGenericValues

open Q476.Algo Q476.CurveTail Filter AlgebraicCurve

variable {L F X : Type*} [Field L] [Field F] [Algebra L F]
  [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]
  [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

theorem Evaluation.fibers (E : Evaluation L F X) (t : F) (ht : Transcendental L t) (a : L) :
    Set.Finite {x | E.value t x = a} := by
  have nz : t + algebraMap L F (-a) ≠ 0 := by
    rw [map_neg, ← sub_eq_add_neg, sub_ne_zero]
    intro eq
    exact ht (eq.symm ▸ isAlgebraic_algebraMap _)
  have ev : ∀ᶠ x in cofinite, E.value t x ≠ a := by
    filter_upwards [E.eventually_ne_zero nz, E.add t (algebraMap L F (-a)),
      E.const (-a)] with x notzero add scalar
    intro equal
    exact notzero (by rw [add, scalar, equal, add_neg_cancel])
  have finite : Set.Finite {x | ¬ E.value t x ≠ a} := ev
  exact finite.subset (fun _ h => not_not.mpr h)

variable {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

def Compatible (E : Evaluation L F (Points C)) (σ : F ≃ₐ[L] F)
    (charts : List (Fin d → PolyExpr (Fin d) L)) (j : ℕ) : Prop :=
  ∀ t : F, ∀ᶠ P in cofinite, ∀ Q : Points C,
    partialIterate (projectiveStep charts) j P.val = some Q.val →
      E.value t Q = E.value (σ t) P

theorem affine [IsCurveOver L F] [Algebra.EssFiniteType L F]
    (g : ReturnGeometry C H charts j r surface)
    (E : Evaluation L F (Points C)) (σ : F ≃ₐ[L] F) (compat : Compatible E σ charts j)
    (genus : genusFF L F ≠ 1) (a : Fin d → F)
    (gen : IntermediateField.adjoin L (Set.range a) = ⊤)
    (coords : ∀ i, ∀ᶠ P : Points C in cofinite, P.val.val i = E.value (a i) P) :
    CurveTailAffine.verifier.Complete charts j r C H := by
  obtain ⟨t, ht, _, α, β, hα, eq⟩ := CurveGenusZeroAut.finite_affine_of_genus_ne_one σ genus
  refine CurveTailAffine.complete charts j r C H surface g α β hα
    (fun P => some (E.value t P)) ?_ ?_ ?_
  · intro z
    cases z with
    | none => simp
    | some c => simpa using E.fibers t ht c
  · intro i
    fin_cases i
    · refine ⟨.const 1, .const 1, Eventually.of_forall fun P => ?_⟩
      simp [PolyExpr.value, CurveAffineCheck.point]
    · exact E.rational (fun P => P.val) a gen coords t
  · filter_upwards [compat t, E.add (algebraMap L F α * t) (algebraMap L F β),
      E.mul (algebraMap L F α) t, E.const α, E.const β] with P move plus prod h₁ h₂
    intro Q run
    change some (E.value t Q) = some (α * E.value t P + β)
    rw [move Q run, eq, plus, prod, h₁, h₂]

end Q476.CurveGenericValues
