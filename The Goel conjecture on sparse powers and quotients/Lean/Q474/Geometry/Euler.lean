import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
Diagonal Euler operators in the logarithmic Gauss argument.

The finite sum need not have distinct weights. Eliminating one weight at a
time works even when many lattice points have that same weight.
-/

namespace Q474.Geometry

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every scalar function of the weights preserves a finite eigenvector sum
lying in an invariant subspace. No diagonalizability of the ambient space is
required. -/
theorem reweight_eigenSum
    (W : Submodule K V) (T : V →ₗ[K] V) (hT : ∀ v ∈ W, T v ∈ W)
    (weight : ι → K) (s : Finset ι) (term : ι → V)
    (heig : ∀ i, T (term i) = weight i • term i)
    (hs : ∑ i ∈ s, term i ∈ W) (scalar : K → K) :
    ∑ i ∈ s, scalar (weight i) • term i ∈ W := by
  classical
  induction s using Finset.induction_on generalizing term scalar with
  | empty => simpa only [Finset.sum_empty] using W.zero_mem
  | @insert i s hi ih =>
    have hstep := W.sub_mem (hT _ hs) (W.smul_mem (weight i) hs)
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_insert hi, heig i, sub_self, zero_add] at hstep
    have hdiff : ∑ j ∈ s, (weight j - weight i) • term j ∈ W := by
      simpa only [sub_smul, heig] using hstep
    have heig' : ∀ j, T ((weight j - weight i) • term j) =
        weight j • ((weight j - weight i) • term j) := by
      intro j
      rw [map_smul, heig, smul_comm]
    have hrec := ih (term := fun j => (weight j - weight i) • term j)
      (scalar := fun z => (scalar z - scalar (weight i)) / (z - weight i))
      heig' hdiff
    have hrewrite : ∀ j, ((scalar (weight j) - scalar (weight i)) /
        (weight j - weight i)) • ((weight j - weight i) • term j) =
        scalar (weight j) • term j - scalar (weight i) • term j := by
      intro j
      by_cases h : weight j = weight i
      · simp [h]
      rw [smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr h), sub_smul]
    have hsub : (∑ j ∈ insert i s, scalar (weight j) • term j) -
        scalar (weight i) • (∑ j ∈ insert i s, term j) ∈ W := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi,
          sub_self, zero_add]
      simpa only [hrewrite] using hrec
    simpa only [sub_add_cancel] using W.add_mem hsub (W.smul_mem (scalar (weight i)) hs)

/-- The weight projections used in the proof that an Euler-stable ideal
is homogeneous for the associated one-parameter subgroup. -/
theorem weightPart_mem [DecidableEq K]
    (W : Submodule K V) (T : V →ₗ[K] V) (hT : ∀ v ∈ W, T v ∈ W)
    (weight : ι → K) (s : Finset ι) (term : ι → V)
    (heig : ∀ i, T (term i) = weight i • term i)
    (hs : ∑ i ∈ s, term i ∈ W) (a : K) :
    ∑ i ∈ s with weight i = a, term i ∈ W := by
  classical
  simpa only [Finset.sum_filter, ite_smul, one_smul, zero_smul] using
    reweight_eigenSum W T hT weight s term heig hs
      (fun z => if z = a then 1 else 0)

end Q474.Geometry
