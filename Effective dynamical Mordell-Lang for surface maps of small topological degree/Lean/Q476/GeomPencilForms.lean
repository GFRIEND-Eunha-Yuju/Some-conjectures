import Mathlib
import Q476.GeomPencil
import Q476.GeomCurveSeparation

/-! Linear forms in the homogeneous coordinate ring of the curve. -/

namespace Q476.GeomPencil

open scoped Classical

variable {K I Z : Type*} [Field K] [Fintype I]

noncomputable def linearPolynomial (L : Module.Dual K (I → K)) : MvPolynomial I K :=
  ∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i

theorem homogeneous_linearPolynomial (L : Module.Dual K (I → K)) :
    (linearPolynomial L).IsHomogeneous 1 := by
  unfold linearPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  exact fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem dual_expansion (L : Module.Dual K (I → K)) (v : I → K) :
    (∑ i, L (Pi.single i 1) * v i) = L v := by
  have expansion : (∑ i, v i • (Pi.single i 1 : I → K)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg L expansion
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, mul_comm] using h

@[simp] theorem eval_linearPolynomial (L : Module.Dual K (I → K)) (v : I → K) :
    MvPolynomial.eval v (linearPolynomial L) = L v := by
  simp only [linearPolynomial, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact dual_expansion L v

theorem dual_mem (U : Submodule K (Z → K)) (x : Z → I → K)
    (coords : ∀ i, (fun z => x z i) ∈ U) (L : Module.Dual K (I → K)) :
    L ∘ x ∈ U := by
  have eq : L ∘ x = ∑ i, L (Pi.single i 1) • (fun z => x z i) := by
    funext z
    rw [Finset.sum_apply]
    exact (dual_expansion L (x z)).symm
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => U.smul_mem _ (coords i)

theorem finite_linear_zeros_of_hilbert [TopologicalSpace Z]
    (V : ℕ → Submodule K (Z → K)) [∀ n, Module.Finite K (V n)]
    (product : ∀ {n m : ℕ} {f g : Z → K}, f ∈ V n → g ∈ V m → f * g ∈ V (n + m))
    (x : Z → I → K) (hx : ∀ z, x z ≠ 0)
    (coords : ∀ i, (fun z => x z i) ∈ V 1)
    (distinct : ∀ z w, w ≠ z → ∃ i j, x z i * x w j ≠ x z j * x w i)
    (irreducible : IsPreirreducible (Set.univ : Set Z))
    (closed : ∀ n, ∀ f ∈ V n, IsClosed {z | f z = 0})
    (D : ℕ) (c : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (V n) : ℝ) = (D : ℝ) * n + c)
    (L : Module.Dual K (I → K)) (hn : ∃ z, L (x z) ≠ 0) :
    {z | L (x z) = 0}.Finite := by
  refine GeomCurveZeros.finite_zero_set V product ?_ irreducible closed
    (dual_mem (V 1) x coords L) hn c hilbert
  intro z w
  by_cases h : w = z
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (hx z)
    exact ⟨_, coords i, hi, fun ne => (ne h).elim⟩
  obtain ⟨f, hf, hz, hw⟩ := GeomCurveSeparation.linear_separator
    (V 1) x coords (distinct z w h)
  exact ⟨f, hf, hz, fun _ => hw⟩

end Q476.GeomPencil
