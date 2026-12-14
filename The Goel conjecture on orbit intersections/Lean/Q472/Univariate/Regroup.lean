import Mathlib

/-!
Q472, §6. Restrict a polynomial exponential sum to an arithmetic
progression and collect all terms with the same new base. Choosing
the step to remove torsion ratios is separate from this identity.
-/

noncomputable section

namespace Q472.Univariate.Regroup

variable {ι K : Type*} [Field K] [DecidableEq K]
    (s : Finset ι) (a : ι → Kˣ) (p : ι → Polynomial K) (b d : ℕ)

def coeff (u : Kˣ) : Polynomial K :=
  ∑ i ∈ s with a i ^ d = u,
    (p i).comp (Polynomial.C (b : K) + Polynomial.C (d : K) * Polynomial.X) *
      Polynomial.C ((a i : K) ^ b)

def active : Finset Kˣ :=
  (s.image (fun i => a i ^ d)).filter (fun u => coeff s a p b d u ≠ 0)

theorem coeff_ne_zero_of_mem {u : Kˣ} (hu : u ∈ active s a p b d) :
    coeff s a p b d u ≠ 0 :=
  (Finset.mem_filter.mp hu).2

theorem mem_image_of_mem {u : Kˣ} (hu : u ∈ active s a p b d) :
    u ∈ s.image (fun i => a i ^ d) :=
  (Finset.mem_filter.mp hu).1

theorem regroup (n : ℕ) :
    (∑ i ∈ s, (p i).eval ((b + d * n : ℕ) : K) * (a i : K) ^ (b + d * n)) =
      ∑ u ∈ active s a p b d, (coeff s a p b d u).eval (n : K) * (u : K) ^ n := by
  symm
  calc
    _ = ∑ u ∈ s.image (fun i => a i ^ d),
          (coeff s a p b d u).eval (n : K) * (u : K) ^ n := by
      unfold active
      apply Finset.sum_filter_of_ne
      intro u _ h hz
      apply h
      rw [hz, Polynomial.eval_zero, zero_mul]
    _ = _ := by
      apply Finset.sum_image'
      intro i _
      rw [coeff, Polynomial.eval_finsetSum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hji : a j ^ d = a i ^ d := (Finset.mem_filter.mp hj).2
      rw [← hji]
      simp [pow_add, pow_mul, mul_assoc]

end Q472.Univariate.Regroup
