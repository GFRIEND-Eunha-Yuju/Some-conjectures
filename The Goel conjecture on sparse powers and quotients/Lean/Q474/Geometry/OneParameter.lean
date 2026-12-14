import Q474.Geometry.Euler
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Integer gradings on the coefficient space of Laurent polynomials. -/

namespace Q474.Geometry

noncomputable section

variable {K ι : Type*} [Field K]

/-- Diagonal operator in the monomial basis, used both for the Euler
derivative and for the pullback of a torus translation. -/
def diagonalOperator (a : ι → K) : (ι →₀ K) →ₗ[K] (ι →₀ K) :=
  Finsupp.linearCombination K (fun i => a i • Finsupp.single i (1 : K))

theorem diagonalOperator_single (a : ι → K) (i : ι) (b : K) :
    diagonalOperator a (Finsupp.single i b) = a i • Finsupp.single i b := by
  rw [diagonalOperator, Finsupp.linearCombination_single, smul_comm,
      Finsupp.smul_single b, smul_eq_mul, mul_one]

theorem diagonalOperator_expansion (a : ι → K) (p : ι →₀ K) :
    diagonalOperator a p = ∑ i ∈ p.support, a i • Finsupp.single i (p i) := by
  calc
    diagonalOperator a p =
        diagonalOperator a (∑ i ∈ p.support, Finsupp.single i (p i)) :=
      congrArg (diagonalOperator a) (Finsupp.sum_single p).symm
    _ = _ := by simp only [map_sum, diagonalOperator_single]

/-- Translation invariance of a subspace stable under the Euler operator.
For a Laurent ideal take the submodule obtained by restricting scalars. -/
theorem euler_stable_translate [CharZero K] (w : ι → ℤ)
    (I : Submodule K (ι →₀ K))
    (h : ∀ p ∈ I, diagonalOperator (fun i => (w i : K)) p ∈ I)
    (t : K) (p : ι →₀ K) (hp : p ∈ I) :
    diagonalOperator (fun i => t ^ w i) p ∈ I := by
  classical
  let e : ℤ → K := fun n => (n : K)
  have inj : Function.Injective e := by
    intro a b hab
    exact Int.cast_injective (α := K) hab
  have hinv : Function.LeftInverse (Function.invFun e) e :=
    Function.leftInverse_invFun inj
  have hsum : (∑ i ∈ p.support, Finsupp.single i (p i)) ∈ I := by
    change p.sum Finsupp.single ∈ I
    rw [Finsupp.sum_single]
    exact hp
  have hnew := reweight_eigenSum I _ h (fun i => e (w i)) p.support
    (fun i => Finsupp.single i (p i))
    (fun i => diagonalOperator_single _ _ _) hsum
    (fun z => t ^ Function.invFun e z)
  rw [diagonalOperator_expansion]
  simpa only [hinv _] using hnew

/-- Evaluation and translation are adjoint on the monomial basis. -/
theorem evaluate_diagonal (a x : ι → K) (p : ι →₀ K) :
    Finsupp.linearCombination K x (diagonalOperator a p) =
      Finsupp.linearCombination K (fun i => a i * x i) p := by
  rw [diagonalOperator_expansion, map_sum, Finsupp.linearCombination_apply]
  change _ = ∑ i ∈ p.support, p i • (a i * x i)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ac_rfl

/-- The common zero set of an Euler-stable family is preserved under
the character values of the one-parameter subgroup. -/
theorem translate_common_zero [CharZero K] (w : ι → ℤ)
    (I : Submodule K (ι →₀ K))
    (h : ∀ p ∈ I, diagonalOperator (fun i => (w i : K)) p ∈ I)
    (x : ι → K) (hx : ∀ p ∈ I, Finsupp.linearCombination K x p = 0)
    (t : K) (p : ι →₀ K) (hp : p ∈ I) :
    Finsupp.linearCombination K (fun i => t ^ w i * x i) p = 0 := by
  rw [← evaluate_diagonal]
  exact hx _ (euler_stable_translate w I h t p hp)

end

end Q474.Geometry
