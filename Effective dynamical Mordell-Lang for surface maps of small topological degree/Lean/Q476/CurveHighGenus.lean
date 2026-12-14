import Q476.CurveAffineProjection
import Q476.CurvePlaceProjection
import Q476.CurveCanonicalAssembly

/-! From a function-field identity to a finite-target algorithm on actual
number-field points. Evaluation at a geometric place is only used in proofs. -/

namespace Q476.CurveHighGenus

open AlgebraicCurve AlgebraicCurve.SemilinearAut Q476.Algo

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [IsAlgClosed K]

theorem affine_projection [Algebra.EssFiniteType K F] (σ : F ≃ₐ[K] F)
    {D : Divisor K F} {g : ℕ}
    (rr : ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (g : ℤ)) (hg : 2 ≤ g) :
    ∃ (t : F) (a b : K), a ≠ 0 ∧ Transcendental K t ∧
      (∀ z : Option K, Set.Finite {v : Place K F | CurvePlaceProjection.eval t v = z}) ∧
      Function.Semiconj (CurvePlaceProjection.eval t)
        (fun v : Place K F => (ofAlgAut σ)⁻¹ • v)
        (Option.map fun x => a * x + b) := by
  obtain ⟨t, ht, a, b, ha, law⟩ := CurveCanonicalAssembly.exists_affine_coordinate σ rr hg
  exact ⟨t, a, b, ha, ht, CurvePlaceProjection.finite_fiber ht,
    CurvePlaceProjection.semiconj σ ha law⟩

variable {k X : Type*} [Field k] [NumberField k] [DecidableEq k] [DecidableEq X]

def solve (u : X → X) (Q : X) (target : Finset X) (t : X → Option k)
    (a b : k) (ha : a ≠ 0) (coordinate : k →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (code : kˣ → ℕ) (accurate : CurveHeightCompare.Accurate code)
    (geometric : ∃ (ι : k →+* K) (points : X ↪ Place K F) (σ : F ≃ₐ[K] F)
        (f : F), Transcendental K f ∧
        σ f = algebraMap K F (ι a) * f + algebraMap K F (ι b) ∧
        (∀ P, points (u P) = (ofAlgAut σ)⁻¹ • points P) ∧
        (∀ P, Option.map ι (t P) = CurvePlaceProjection.eval f (points P))) :
    {l : List (ℕ × ℕ) // ∀ n, Covers l n ↔ u^[n] Q ∈ target} := by
  refine CurveAffineProjection.solve u Q target t a b ha ?_ ?_ coordinate nonzero code accurate
  · obtain ⟨ι, points, σ, f, ht, _, _, eval⟩ := geometric
    intro z
    have finite := CurvePlaceProjection.finite_fiber ht (Option.map ι z)
    refine (finite.preimage_embedding points).subset ?_
    intro P h
    change t P = z at h
    exact (eval P).symm.trans (congrArg (Option.map ι) h)
  · obtain ⟨ι, points, σ, f, _, identity, orbit, eval⟩ := geometric
    have inject : Function.Injective (Option.map ι) := by
      intro v w
      cases v <;> cases w <;> simp [ι.injective.eq_iff]
    have semiconj := CurvePlaceProjection.semiconj σ ((map_ne_zero ι).mpr ha) identity
    intro P
    apply inject
    rw [eval, orbit, semiconj (points P), ← eval]
    cases t P <;> simp [map_add, map_mul]

end Q476.CurveHighGenus
