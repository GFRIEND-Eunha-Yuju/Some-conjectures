import Q476.ClosureCone
namespace Q476.Algo
open MvPolynomial TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

theorem cone_nonempty {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin d) K)) (hp : I.IsPrime)
    (hg : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (hd : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) = 3) :
    {z : NormalPoint K d | z.val ∈ zeroLocus K I}.Nonempty := by
  classical
  letI := hp
  by_contra none
  have vert (v : Fin d → K) (hv : v ∈ zeroLocus K I) : v = 0 := by
    by_contra hn
    obtain ⟨z,hz,_⟩ := cone_normalize I hg v hv hn
    exact none ⟨z,hz⟩
  let f := Algebra.ofId K (MvPolynomial (Fin d) K ⧸ I)
  have onto : Function.Surjective f := by
    intro t
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨eval 0 p, ?_⟩
    change Ideal.Quotient.mk I (C (eval 0 p)) = _
    apply Ideal.Quotient.eq.mpr
    apply cone_mem_of_vanish I
    intro v hv
    rw [vert v hv,map_sub,eval_C,sub_self]
  have h := trdeg_le_of_surjective f onto
  rw [hd,trdeg_eq_zero (R := K) (A := K)] at h
  norm_num at h

end Q476.Algo

