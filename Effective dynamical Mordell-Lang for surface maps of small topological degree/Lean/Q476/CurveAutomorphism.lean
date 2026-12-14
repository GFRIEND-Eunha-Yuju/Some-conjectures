import Q476.CurveRationalPlaces
import Q476.CurveAffineGeometry
import Q476.CurveBranchSearch

/-! The relation on singular points is needed only to prove termination. -/

namespace Q476.CurveAutomorphism

open Q476.Algo Q476.CurveRationalGraph AlgebraicCurve AlgebraicCurve.SemilinearAut Filter

variable {L F : Type*} [Field L] [Field F] [Algebra L F] [IsCurveOver L F]
  [IsAlgClosed L] {d : ℕ}

theorem affine_graph (ν : Place L F → NormalPoint L d)
    (C : DNF (Fin d) L)
    (image : ∀ x : NormalPoint L d, DNF.Holds C x.val ↔ ∃ v, ν v = x)
    (fibers : ∀ x, Set.Finite {v | ν v = x})
    (represented : ∀ f : F, Represented ν f) (t : F) (ht : Transcendental L t) :
    ∃ R : DNF (Fin d ⊕ Fin 2) L, ∀ P : NormalPoint L d, ∀ y : Fin 2 → L,
      DNF.Holds R (Sum.elim P.val y) ↔
        ∃ v, ν v = P ∧ CurveAffineCheck.point (CurvePlaceProjection.eval t v) = y := by
  refine exists_relation ν (fun v => CurveAffineCheck.point (CurvePlaceProjection.eval t v))
    C image fibers ?_
  have nz : t ≠ 0 := by
    intro eq
    apply ht
    rw [eq, ← map_zero (algebraMap L F)]
    exact isAlgebraic_algebraMap _
  have value : ∀ᶠ v : Place L F in cofinite,
      v.HasValue t (v.evalAt t) := by
    filter_upwards [almost_unit (L := L) nz] with v hv
    exact CurvePlaceProjection.value_of_mem (v.mem_of_ord_nonneg nz hv.ge)
  intro i
  fin_cases i
  · refine rational_of_hasValue ν represented _ (algebraMap L F 1) ?_
    filter_upwards [value] with v hv
    rw [CurvePlaceProjection.eval_of_value hv]
    exact v.hasValue_algebraMap 1
  · refine rational_of_hasValue ν represented _ t ?_
    filter_upwards [value] with v hv
    rw [CurvePlaceProjection.eval_of_value hv]
    exact hv

theorem finite_pullback [DecidableEq L]
    (charts : List (Fin d → PolyExpr (Fin d) L)) (r : ℕ) (C H : DNF (Fin d) L)
    (ν : Place L F → NormalPoint L d)
    (image : ∀ x : NormalPoint L d, DNF.Holds C x.val ↔ ∃ v, ν v = x)
    (fibers : ∀ x, Set.Finite {v | ν v = x})
    (finite : Set.Finite {x : NormalPoint L d | DNF.Holds C x.val ∧
      ∃ p, partialIterate (projectiveStep charts) r x = some p ∧ DNF.Holds H p.val}) :
    Set.Finite {v | ∃ p, partialIterate (projectiveStep charts) r (ν v) = some p ∧
      DNF.Holds H p.val} := by
  apply (finite.biUnion (fun x _ => fibers x)).subset
  intro v hv
  exact Set.mem_iUnion.mpr ⟨ν v, Set.mem_iUnion.mpr ⟨⟨(image _).mpr ⟨v, rfl⟩, hv⟩, rfl⟩⟩

end Q476.CurveAutomorphism
