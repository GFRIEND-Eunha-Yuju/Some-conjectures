import Mathlib
import Q476.GeomClearVisible
import Q476.GeomVisibleSpan
import Q476.GeomMixedRank
import Q476.GeomFaces

/-! The degree multiplier under a projection of a surface graph.
The variables of the omitted blocks are held at one large fixed degree.
The comparison is uniform in the degree of the remaining blocks. -/

namespace Q476.GeomProjection

open GeomClearVisible GeomFaces
open scoped Pointwise

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem projection_bounds
    (U V : ℕ → Submodule K E)
    [∀ n, FiniteDimensional K (U n)] [∀ n, FiniteDimensional K (V n)]
    (hU : Monotone U) (hV : Monotone V)
    (oneU : (1 : E) ∈ U 0) (oneV : (1 : E) ∈ V 0)
    (mulU : ∀ n m, ∀ x ∈ U n, ∀ y ∈ U m, x * y ∈ U (n+m))
    (mulV : ∀ n m, ∀ x ∈ V n, ∀ y ∈ V m, x * y ∈ V (n+m))
    [FiniteDimensional (visible U) E]
    (generates : IntermediateField.adjoin (visible U) (⋃ t, (V t : Set E)) = ⊤) :
    FaceBounds (fun n => Module.finrank K (U n))
      (fun t n => Module.finrank K (U n * V t)) (Module.finrank (visible U) E) := by
  intro M
  obtain ⟨N, hN⟩ := GeomVisibleSpan.eventually_span_eq_top
    (visible U) V hV mulV oneV generates
  obtain ⟨c, hc⟩ := GeomMixedRank.finrank_bounds_product U (visible U) (V (max M N))
    (mem_visible U) mulU (hN _ (le_max_right M N)) (clear_finset U hU oneU mulU)
  exact ⟨max M N, c, 0, le_max_left M N, fun n _ => hc n⟩

theorem pow_mono (A : Submodule K E) (h : (1 : E) ∈ A) :
    Monotone (fun n : ℕ => A ^ n) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [pow_succ]
  simpa only [mul_one] using Submodule.mul_mem_mul hx h

theorem pow_mul (A : Submodule K E) (n m : ℕ) (x : E) (hx : x ∈ A ^ n)
    (y : E) (hy : y ∈ A ^ m) : x * y ∈ A ^ (n+m) := by
  rw [_root_.pow_add]
  exact Submodule.mul_mem_mul hx hy

/-- The filtration by products of homogeneous coordinates on a chart. -/
noncomputable def functionField (A : Submodule K E) : IntermediateField K E :=
  visible (fun n => A ^ n)

/-- A shift of the visible degree absorbs all denominators from the
omitted factors, even if the projection is inseparable. -/
theorem projection_of_products (A B : Submodule K E)
    [∀ n : ℕ, FiniteDimensional K ↥(A ^ n)] [∀ n : ℕ, FiniteDimensional K ↥(B ^ n)]
    (hA : (1 : E) ∈ A) (hB : (1 : E) ∈ B)
    [hfin : FiniteDimensional (functionField A) E]
    (generates : IntermediateField.adjoin (functionField A) (⋃ t : ℕ, (↑(B ^ t) : Set E)) = ⊤) :
    FaceBounds (fun n => Module.finrank K ↥(A ^ n))
      (fun t n => Module.finrank K ↥(A ^ n * B ^ t)) (Module.finrank (functionField A) E) := by
  have first : (1 : E) ∈ A ^ (0 : ℕ) := by simp
  have second : (1 : E) ∈ B ^ (0 : ℕ) := by simp
  letI : FiniteDimensional (visible (fun n : ℕ => A ^ n)) E := hfin
  exact projection_bounds (fun n => A ^ n) (fun n => B ^ n)
    (pow_mono A hA) (pow_mono B hB) first second (pow_mul A) (pow_mul B) generates

end Q476.GeomProjection
