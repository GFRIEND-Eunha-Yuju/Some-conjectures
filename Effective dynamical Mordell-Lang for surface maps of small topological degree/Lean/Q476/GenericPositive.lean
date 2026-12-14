import Q476.GenericMixedSign
import Q476.GenericPositiveGrid
import Q476.GenericPositiveShift
import Q476.GenericQuadratic
import Q476.GeomMappedField
import Q476.AlgoMixed

namespace Q476.GenericPositive

open GeomProjection GeomFinitePowers Filter
open scoped Pointwise

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- The quadratic growth of the image and the uniform denominator shift
    force the mixed coefficient to be positive. -/
theorem positive (A B : Submodule L E) [FiniteDimensional L A] [FiniteDimensional L B]
    (oneA : (1 : E) ∈ A) (oneB : (1 : E) ∈ B)
    (gen : functionField A = ⊤) (dim : Algebra.trdeg L E = 2)
    (φ : E →ₐ[L] E) (eq : B = A.map φ.toLinearMap)
    (a b c u v w : ℝ) (N : ℕ)
    (h : ∀ i j : ℕ, N ≤ i → N ≤ j →
      (Module.finrank L ↥(A ^ i * B ^ j) : ℝ) =
        a * (i : ℝ)^2 + b * (j : ℝ)^2 + c * i * j + u * i + v * j + w) :
    0 < c := by
  obtain ⟨r, step⟩ := GenericPositiveShift.shift A B oneA gen
  refine GenericMixedSign.positive (fun i j : ℕ => Module.finrank L ↥(A ^ i * B ^ j))
    a b c u v w N h 2 ?_ r (step N)
  intro n
  have mapped : Module.finrank L ↥(B ^ (2*n)) = Module.finrank L ↥(A ^ (2*n)) := by
    rw [eq, ← GeomMappedField.map_pow, GeomMappedField.finrank_map]
  have unit : (1 : E) ∈ A ^ N := GeomProjection.pow_mono A oneA (Nat.zero_le N) (by simp)
  have incl : B ^ (2*n) ≤ A ^ N * B ^ (2*n+N) := by
    intro x hx
    have hx' : x ∈ B ^ (2*n+N) :=
      GeomProjection.pow_mono B oneB (Nat.le_add_right (2*n) N) hx
    simpa only [one_mul] using Submodule.mul_mem_mul unit hx'
  letI := finite_pow A N
  letI := finite_pow B (2*n+N)
  letI := finite_mul (A ^ N) (B ^ (2*n+N))
  exact (GenericPositiveGrid.lower A oneA gen dim n).trans
    (mapped.ge.trans (Submodule.finrank_mono incl))

/-- Every iterate has an eventual mixed difference in the positive integers. -/
theorem has_mixed (A : Submodule L E) [FiniteDimensional L A]
    (one : (1 : E) ∈ A) (gen : functionField A = ⊤)
    (dim : Algebra.trdeg L E = 2) (φ : E →ₐ[L] E) (k : ℕ)
    (poly : GenericQuadratic.PolynomialLaw (Algo.mixedHilbert A φ k)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      Algo.mixedHilbert A φ k (n+1) (n+1) + Algo.mixedHilbert A φ k n n =
      Algo.mixedHilbert A φ k (n+1) n + Algo.mixedHilbert A φ k n (n+1) + D := by
  obtain ⟨a, b, c, u, v, w, N, h⟩ := poly
  letI := finite_map A (φ ^ k)
  apply GenericMixedSign.difference (Algo.mixedHilbert A φ k) a b c u v w N h
  exact positive A (A.map (φ ^ k).toLinearMap) one
    (GeomMappedField.one_mem_map A (φ ^ k) one) gen dim (φ ^ k) rfl a b c u v w N h

end Q476.GenericPositive
