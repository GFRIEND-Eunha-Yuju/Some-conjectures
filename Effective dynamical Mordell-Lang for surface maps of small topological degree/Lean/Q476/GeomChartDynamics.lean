import Mathlib
import Q476.GeomDynamics
import Q476.GeomChartRank
import Q476.GeomSurfaceCertificate

/-! The connection between the coordinate functions of a triple graph
on a dense chart and the pullback embedding of its function field. -/

namespace Q476.GeomChartDynamics

open GeomSurfaceCertificate GeomProjection GeomRankLimit GeomFaces
open scoped Pointwise

variable {K E X J : Type*} [Field K] [Field E] [Algebra K E] [Fintype J]

/-- The same normalized vector is pulled back twice. No independence
hypothesis on the homogeneous coordinates is needed. -/
noncomputable def chart_projections (x : X → Fin 2 → J → K) (y : X → J → K)
    (R : Subalgebra K (X → K)) (a : (Sigma (fun _ : Fin 2 => J) ⊕ J) → R)
    (ha : ∀ i, (a i : X → K) = coordinates x y i)
    (η : R →ₐ[K] E) (hη : Function.Injective η)
    (φ : E →ₐ[K] E) (f : J → E)
    (h0 : ∀ j, η (a (Sum.inl ⟨0,j⟩)) = f j)
    (h1 : ∀ j, η (a (Sum.inr j)) = φ (f j))
    (h2 : ∀ j, η (a (Sum.inl ⟨1,j⟩)) = φ (φ (f j)))
    (A : Submodule K E) (hA : A = Submodule.span K (Set.range f))
    (one : (1 : E) ∈ A) (generates : functionField A = ⊤)
    (b S d₁ d₂ : ℕ) (hb : 0 < b) (rank : Module.finrank φ.fieldRange E = b)
    (base : HasLeading (fun n : ℕ => Module.finrank K ↥(A ^ n)) ((S : ℝ) / 2))
    (first : HasLeading (fun n : ℕ => Module.finrank K ↥((A * A.map φ.toLinearMap) ^ n))
      ((1 + (b : ℝ)) * S / 2 + d₁))
    (second : HasLeading (fun n : ℕ => Module.finrank K
      ↥((A * (A.map φ.toLinearMap).map φ.toLinearMap) ^ n))
      ((1 + (b : ℝ) ^ 2) * S / 2 + d₂)) :
    ProjectionBounds (dimensions x y) b S d₁ d₂ := by
  have image (g : J → E) :
      (Submodule.span K (Set.range g)).map φ.toLinearMap =
        Submodule.span K (Set.range fun j => φ (g j)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have eq : dimensions x y = (fun n : Fin 3 → ℕ => Module.finrank K
      ↥(A ^ n 0 * (A.map φ.toLinearMap) ^ n 1 *
        ((A.map φ.toLinearMap).map φ.toLinearMap) ^ n 2)) := by
    funext n
    unfold dimensions
    rw [GeomChartRank.hilbert_eq_finrank_ranges (D := fun _ : Fin 2 => J)
      x y R a ha η hη n]
    apply congrArg (fun U : Submodule K E => Module.finrank K U)
    have firstEq : (fun j : J => η (a (Sum.inl ⟨0,j⟩))) = f := funext h0
    have middleEq : (fun j : J => η (a (Sum.inr j))) = (fun j => φ (f j)) := funext h1
    have lastEq : (fun j : J => η (a (Sum.inl ⟨1,j⟩))) = (fun j => φ (φ (f j))) :=
      funext h2
    rw [firstEq, middleEq, lastEq, hA, image, image]
  letI : FiniteDimensional K A := by
    rw [hA]
    exact Module.Finite.span_of_finite K (Set.finite_range f)
  rw [eq]
  exact GeomDynamics.projectionBounds A (A.map φ.toLinearMap)
    ((A.map φ.toLinearMap).map φ.toLinearMap) φ rfl rfl one generates b S d₁ d₂
    hb rank base first second

end Q476.GeomChartDynamics
