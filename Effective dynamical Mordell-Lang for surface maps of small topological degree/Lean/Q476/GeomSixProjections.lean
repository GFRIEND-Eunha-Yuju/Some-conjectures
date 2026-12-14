import Mathlib
import Q476.GeomProjection
import Q476.GeomFaces
import Q476.GeomFunctionField

/-! Six projections of the three-block product filtration.  The input
dimensions on the surface and the two graphs are counted only once. -/

namespace Q476.GeomSixProjections

open GeomRankLimit GeomFaces GeomProjection
open scoped Pointwise

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem transport {U U' : ℕ → ℕ} {W W' : ℕ → ℕ → ℕ} {r r' : ℕ}
    (h : FaceBounds U W r) (hr : r = r') (hu : ∀ n, U n = U' n)
    (hw : ∀ t n, W t n = W' t n) : FaceBounds U' W' r' := by
  rw [funext hu, funext (fun t => funext (hw t)), hr] at h
  exact h

private theorem mul_contains_one {U V : Submodule K E}
    (hu : (1 : E) ∈ U) (hv : (1 : E) ∈ V) : (1 : E) ∈ U * V := by
  simpa only [one_mul] using Submodule.mul_mem_mul hu hv

/-- Read the single-coordinate and pairwise bounds in orbit order.
The two successive pair graphs have the same diagonal dimensions. -/
noncomputable def projectionBounds (A B C : Submodule K E) (b S d₁ d₂ : ℕ)
    [∀ n : ℕ, FiniteDimensional K ↥(A ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥(B ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥(C ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥((A * B) ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥((A * C) ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥((B * C) ^ n)]
    [FiniteDimensional (functionField A) E]
    [FiniteDimensional (functionField B) E]
    [FiniteDimensional (functionField C) E]
    [FiniteDimensional (functionField (A * B)) E]
    [FiniteDimensional (functionField (A * C)) E]
    [FiniteDimensional (functionField (B * C)) E]
    (hA : (1 : E) ∈ A) (hB : (1 : E) ∈ B) (hC : (1 : E) ∈ C)
    (rank₀ : Module.finrank (functionField A) E = 1)
    (rank₁ : Module.finrank (functionField B) E = b)
    (rank₂ : Module.finrank (functionField C) E = b ^ 2)
    (rank₀₁ : Module.finrank (functionField (A * B)) E = 1)
    (rank₀₂ : Module.finrank (functionField (A * C)) E = 1)
    (rank₁₂ : Module.finrank (functionField (B * C)) E = b)
    (gen₀ : IntermediateField.adjoin (functionField A)
      (⋃ t : ℕ, (↑((B * C) ^ t) : Set E)) = ⊤)
    (gen₁ : IntermediateField.adjoin (functionField B)
      (⋃ t : ℕ, (↑((A * C) ^ t) : Set E)) = ⊤)
    (gen₂ : IntermediateField.adjoin (functionField C)
      (⋃ t : ℕ, (↑((A * B) ^ t) : Set E)) = ⊤)
    (gen₀₁ : IntermediateField.adjoin (functionField (A * B))
      (⋃ t : ℕ, (↑(C ^ t) : Set E)) = ⊤)
    (gen₀₂ : IntermediateField.adjoin (functionField (A * C))
      (⋃ t : ℕ, (↑(B ^ t) : Set E)) = ⊤)
    (gen₁₂ : IntermediateField.adjoin (functionField (B * C))
      (⋃ t : ℕ, (↑(A ^ t) : Set E)) = ⊤)
    (dimB : ∀ n : ℕ, Module.finrank K ↥(B ^ n) = Module.finrank K ↥(A ^ n))
    (dimC : ∀ n : ℕ, Module.finrank K ↥(C ^ n) = Module.finrank K ↥(A ^ n))
    (dimBC : ∀ n : ℕ, Module.finrank K ↥((B * C) ^ n) =
      Module.finrank K ↥((A * B) ^ n))
    (baseLeading : HasLeading (fun n : ℕ => Module.finrank K ↥(A ^ n)) ((S : ℝ) / 2))
    (pair₁Leading : HasLeading (fun n : ℕ => Module.finrank K ↥((A * B) ^ n))
      ((1 + (b : ℝ)) * S / 2 + d₁))
    (pair₂Leading : HasLeading (fun n : ℕ => Module.finrank K ↥((A * C) ^ n))
      ((1 + (b : ℝ) ^ 2) * S / 2 + d₂)) :
    ProjectionBounds (fun n => Module.finrank K ↥(A ^ n 0 * B ^ n 1 * C ^ n 2))
      b S d₁ d₂ := by
  have hAB := mul_contains_one hA hB
  have hAC := mul_contains_one hA hC
  have hBC := mul_contains_one hB hC
  refine ⟨(fun n => Module.finrank K ↥(A ^ n)),
    (fun n => Module.finrank K ↥((A * B) ^ n)),
    (fun n => Module.finrank K ↥((A * C) ^ n)),
    baseLeading, pair₁Leading, pair₂Leading, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine transport (projection_of_products A (B * C) hA hBC gen₀) rank₀
      (fun _ => rfl) ?_
    intro t n
    change Module.finrank K ↥(A ^ n * (B * C) ^ t) =
      Module.finrank K ↥(A ^ n * B ^ t * C ^ t)
    rw [mul_pow, mul_assoc]
  · refine transport (projection_of_products B (A * C) hB hAC gen₁) rank₁
      dimB ?_
    intro t n
    change Module.finrank K ↥(B ^ n * (A * C) ^ t) =
      Module.finrank K ↥(A ^ t * B ^ n * C ^ t)
    rw [mul_pow, ← mul_assoc, mul_comm (B ^ n) (A ^ t)]
  · refine transport (projection_of_products C (A * B) hC hAB gen₂) rank₂
      dimC ?_
    intro t n
    change Module.finrank K ↥(C ^ n * (A * B) ^ t) =
      Module.finrank K ↥(A ^ t * B ^ t * C ^ n)
    rw [mul_pow, mul_comm (C ^ n) (A ^ t * B ^ t)]
  · refine transport (projection_of_products (A * B) C hAB hC gen₀₁) rank₀₁
      (fun _ => rfl) ?_
    intro t n
    change Module.finrank K ↥((A * B) ^ n * C ^ t) =
      Module.finrank K ↥(A ^ n * B ^ n * C ^ t)
    rw [mul_pow]
  · refine transport (projection_of_products (A * C) B hAC hB gen₀₂) rank₀₂
      (fun _ => rfl) ?_
    intro t n
    change Module.finrank K ↥((A * C) ^ n * B ^ t) =
      Module.finrank K ↥(A ^ n * B ^ t * C ^ n)
    rw [mul_pow, mul_right_comm (A ^ n) (C ^ n) (B ^ t)]
  · refine transport (projection_of_products (B * C) A hBC hA gen₁₂) rank₁₂
      dimBC ?_
    intro t n
    change Module.finrank K ↥((B * C) ^ n * A ^ t) =
      Module.finrank K ↥(A ^ t * B ^ n * C ^ n)
    rw [mul_pow, mul_comm (B ^ n * C ^ n) (A ^ t), mul_assoc]

/-- The same full function field for the product supplies all six
generation hypotheses, independent of the ordering of the blocks. -/
noncomputable def projectionBoundsOfTop (A B C : Submodule K E) (b S d₁ d₂ : ℕ)
    [∀ n : ℕ, FiniteDimensional K ↥(A ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥(B ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥(C ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥((A * B) ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥((A * C) ^ n)]
    [∀ n : ℕ, FiniteDimensional K ↥((B * C) ^ n)]
    [FiniteDimensional (functionField A) E]
    [FiniteDimensional (functionField B) E]
    [FiniteDimensional (functionField C) E]
    [FiniteDimensional (functionField (A * B)) E]
    [FiniteDimensional (functionField (A * C)) E]
    [FiniteDimensional (functionField (B * C)) E]
    (hA : (1 : E) ∈ A) (hB : (1 : E) ∈ B) (hC : (1 : E) ∈ C)
    (rank₀ : Module.finrank (functionField A) E = 1)
    (rank₁ : Module.finrank (functionField B) E = b)
    (rank₂ : Module.finrank (functionField C) E = b ^ 2)
    (rank₀₁ : Module.finrank (functionField (A * B)) E = 1)
    (rank₀₂ : Module.finrank (functionField (A * C)) E = 1)
    (rank₁₂ : Module.finrank (functionField (B * C)) E = b)
    (htop : functionField (A * B * C) = ⊤)
    (dimB : ∀ n : ℕ, Module.finrank K ↥(B ^ n) = Module.finrank K ↥(A ^ n))
    (dimC : ∀ n : ℕ, Module.finrank K ↥(C ^ n) = Module.finrank K ↥(A ^ n))
    (dimBC : ∀ n : ℕ, Module.finrank K ↥((B * C) ^ n) =
      Module.finrank K ↥((A * B) ^ n))
    (baseLeading : HasLeading (fun n : ℕ => Module.finrank K ↥(A ^ n)) ((S : ℝ) / 2))
    (pair₁Leading : HasLeading (fun n : ℕ => Module.finrank K ↥((A * B) ^ n))
      ((1 + (b : ℝ)) * S / 2 + d₁))
    (pair₂Leading : HasLeading (fun n : ℕ => Module.finrank K ↥((A * C) ^ n))
      ((1 + (b : ℝ) ^ 2) * S / 2 + d₂)) :
    ProjectionBounds (fun n => Module.finrank K ↥(A ^ n 0 * B ^ n 1 * C ^ n 2))
      b S d₁ d₂ := by
  refine projectionBounds A B C b S d₁ d₂ hA hB hC rank₀ rank₁ rank₂ rank₀₁ rank₀₂ rank₁₂
    ?_ ?_ ?_ ?_ ?_ ?_ dimB dimC dimBC baseLeading pair₁Leading pair₂Leading
  · apply GeomFunctionField.generates_of_top A (B * C)
    rw [← mul_assoc]
    exact htop
  · apply GeomFunctionField.generates_of_top B (A * C)
    rw [mul_left_comm B A C, ← mul_assoc]
    exact htop
  · apply GeomFunctionField.generates_of_top C (A * B)
    rw [mul_comm C (A * B)]
    exact htop
  · exact GeomFunctionField.generates_of_top (A * B) C htop
  · apply GeomFunctionField.generates_of_top (A * C) B
    rw [mul_right_comm A C B]
    exact htop
  · apply GeomFunctionField.generates_of_top (B * C) A
    rw [mul_comm (B * C) A, ← mul_assoc]
    exact htop

end Q476.GeomSixProjections
