import Q476.NormalNoetherian
import Q476.GeomPencilTransfer

/-! Closedness and irreducibility of the normalized locus of a homogeneous prime. -/

namespace Q476.Algo

open TopologicalSpace MvPolynomial
open scoped Q476.Algo.Zariski

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d : ℕ} (J : Ideal (MvPolynomial (Fin d) K))

theorem cone_closed (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K)) :
    IsClosed {z : NormalPoint K d | z.val ∈ zeroLocus K J} := by
  apply closure_eq_iff_isClosed.mp
  refine Set.Subset.antisymm ?_ subset_closure
  intro z hz f hf
  change eval z.val f = 0
  calc
    _ = eval z.val (∑ n ∈ Finset.range (f.totalDegree + 1), homogeneousComponent n f) :=
      congrArg (eval z.val) (sum_homogeneousComponent f).symm
    _ = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      have sub : {x : NormalPoint K d | x.val ∈ zeroLocus K J} ⊆
          {x : NormalPoint K d | eval x.val (homogeneousComponent n f) = 0} :=
        fun _ hx => hx _ (homogeneousComponent_mem_of_mem hj hf n)
      exact closure_minimal sub
        (isClosed_homogeneous_zero (homogeneousComponent_isHomogeneous n f)) hz

/-- Every nonzero point of the affine cone is a scalar multiple of a
normalized point of the same cone. -/
theorem cone_normalize (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (v : Fin d → K) (hv : v ∈ zeroLocus K J) (hn : v ≠ 0) :
    ∃ z : NormalPoint K d, z.val ∈ zeroLocus K J ∧ ∃ t : K, v = t • z.val := by
  classical
  let w : {v : Fin d → K // v ≠ 0} := ⟨v, hn⟩
  have he : (decode w).val = (v (pivot w))⁻¹ • v := by
    funext i
    change v i / v (pivot w) = (v (pivot w))⁻¹ * v i
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨decode w, ?_, v (pivot w), ?_⟩
  · rw [he]
    exact GeomPencilTransfer.cone_of_homogeneous J hj v hv _
  · rw [he, smul_smul, mul_inv_cancel₀ (show v (pivot w) ≠ 0 from pivot_ne_zero w), one_smul]

variable [IsAlgClosed K] [J.IsPrime]

theorem cone_mem_of_vanish (f : MvPolynomial (Fin d) K)
    (h : ∀ v ∈ zeroLocus K J, eval v f = 0) : f ∈ J := by
  have hm : f ∈ vanishingIdeal K (zeroLocus K J) := fun v hv => h v hv
  rw [vanishingIdeal_zeroLocus_eq_radical, (inferInstance : J.IsPrime).radical] at hm
  exact hm

/-- An extra coordinate factor ensures vanishing at the vertex, even if
both homogeneous neighbourhoods are defined by constants. -/
theorem cone_preirreducible (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K)) :
    IsPreirreducible {z : NormalPoint K d | z.val ∈ zeroLocus K J} := by
  rintro U V hU hV ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  obtain ⟨p, n, hp, hpx, hpU⟩ := homogeneous_neighbourhood hU x hxu
  obtain ⟨q, m, hq, hqy, hqV⟩ := homogeneous_neighbourhood hV y hyv
  obtain ⟨i, hi, _⟩ := x.property
  by_contra empty
  have product : X i * (p * q) ∈ J := by
    apply cone_mem_of_vanish J
    intro v hv
    rw [map_mul, eval_X]
    by_cases zero : v = 0
    · rw [zero, Pi.zero_apply, zero_mul]
    obtain ⟨z, hz, t, rfl⟩ := cone_normalize J hj v hv zero
    rw [(hp.mul hq).eval_smul, map_mul]
    by_cases hu : z ∈ U
    · have hv' : z ∉ V := fun h => empty ⟨z, hz, hu, h⟩
      rw [hqV z hv', mul_zero, mul_zero, mul_zero]
    · rw [hpU z hu, zero_mul, mul_zero, mul_zero]
  have prime : J.IsPrime := inferInstance
  rcases prime.mem_or_mem product with h | h
  · have he : eval x.val (X i : MvPolynomial (Fin d) K) = 0 := hx _ h
    rw [eval_X, hi] at he
    exact one_ne_zero he
  rcases prime.mem_or_mem h with h | h
  · exact hpx (hx p h)
  · exact hqy (hy q h)

end Q476.Algo
