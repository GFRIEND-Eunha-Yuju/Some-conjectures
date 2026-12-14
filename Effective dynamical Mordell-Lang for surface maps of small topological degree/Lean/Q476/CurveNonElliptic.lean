import Q476.CurveGenusZeroAut
import Q476.CurveFieldDescent
import Q476.CurveFiniteValues

/-! Simultaneous descent of a finite affine projection and the finitely
many values used by the algorithm, in every genus other than one. -/

namespace Q476.CurveNonElliptic

open AlgebraicCurve AlgebraicCurve.SemilinearAut

variable {X K F : Type*} [Field K] [CharZero K] [Algebra ℚ K]
  [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

theorem exists_projection (u : X → X) (Q : X) (target : Finset X)
    (points : X ↪ Place K F) (σ : F ≃ₐ[K] F)
    (compatible : ∀ P, points (u P) = (ofAlgAut σ)⁻¹ • points P)
    (hg : genusFF K F ≠ 1) :
    ∃ E : IntermediateField ℚ K, NumberField E ∧
      ∃ (a b : E) (w : X → Option E), a ≠ 0 ∧
        ∃ (ι : E →+* K) (v : X → Option K),
          (∀ z, Set.Finite {P | v P = z}) ∧
          (∀ P, v (u P) = Option.map (fun y => ι a * y + ι b) (v P)) ∧
          Option.map ι (w Q) = v Q ∧ ∀ P ∈ target, Option.map ι (w P) = v P := by
  obtain ⟨t, a, b, ha, _, fibers, semi⟩ :=
    CurveGenusZeroAut.affine_projection σ hg
  let v := fun P => CurvePlaceProjection.eval t (points P)
  obtain ⟨E, finite, ea, eb, w, start, values⟩ :=
    CurveFieldDescent.exists_descent a b v Q target
  refine ⟨E, CurveFieldDescent.numberField E finite, ⟨a, ea⟩, ⟨b, eb⟩,
    w, ?_, E.toSubfield.subtype, v, ?_, ?_, start, values⟩
  · intro h
    exact ha (congrArg (fun z : E => (z : K)) h)
  · intro z
    exact (fibers z).preimage_embedding points
  · intro P
    unfold v
    rw [compatible]
    exact semi (points P)

end Q476.CurveNonElliptic
