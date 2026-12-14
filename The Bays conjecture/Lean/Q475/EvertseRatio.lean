import Mathlib
import Evertse1984.AdmissiblePoints
import Evertse1984.PolynomialValues
import ArithmeticHeights.Northcott

noncomputable section
namespace Q475
open NumberField IsDedekindDomain Height
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

/-- Evertse's admissibility alternative applied to coefficients times units. -/
theorem evertse_ratio (S : Finset (HeightOneSpectrum (𝓞 K))) (ι : Type) [Fintype ι] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (a : ι → K) (u : ι → Kˣ),
      (∀ i, a i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
      (∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      (∀ i, a i ≠ 0) → (∑ i, a i * (u i : K)) = 0 →
      (∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, a i * (u i : K)) ≠ 0) →
      ∀ i j, mulHeight₁ ((u i : K) / (u j : K)) ≤
        max B ((∏ k, mulHeight₁ (a k)) ^ 2) * (mulHeight₁ (a j) * mulHeight₁ (a i)) := by
  obtain ⟨B,hB⟩ := exists_forall_admissible_mulHeight_le S ι (c := 1) (d := 1/2)
    (by norm_num) (by norm_num)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro a u ha hu hn hs hsub i j
  let x := fun k => a k * (u k : K)
  have hx : x ≠ 0 := fun e => mul_ne_zero (hn i) (u i).ne_zero (congrFun e i)
  have hp : (∏ k, placeProd S Set.univ (fun v => v (x k))) ≤ ∏ k, mulHeight₁ (a k) := by
    refine Finset.prod_le_prod₀ (fun k _ => placeProd_nonneg S _ fun v _ => apply_nonneg v _) ?_
    intro k _
    unfold x
    rw [placeProd_univ_mul_unit S _ (hu k)]
    exact placeProd_le_mulHeight₁ S _ _
  have hH : mulHeight x ≤ max (max 1 B) ((∏ k, mulHeight₁ (a k)) ^ 2) := by
    by_cases h : (∏ k, mulHeight₁ (a k)) ≤ Real.sqrt (mulHeight x)
    · refine le_max_of_le_left (le_max_of_le_right (hB x hx
        (fun k => mul_mem (ha k) (Set.mem_integer_of_mem_unit (hu k))) ?_ hs hsub))
      rw [one_mul, ← Real.sqrt_eq_rpow]
      exact hp.trans h
    · have hs' := Real.sq_sqrt (mulHeight_pos x).le
      exact le_max_of_le_right (hs' ▸ (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge h) 2))
  have he : (u i : K) / (u j : K) = x i / x j * (a j / a i) := by
    unfold x
    field_simp [hn i,hn j]
  rw [he]
  refine (mulHeight₁_mul_le _ _).trans (mul_le_mul
    ((mulHeight₁_div_le_mulHeight x i j).trans hH) ?_ (mulHeight₁_pos _).le
    ((zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)))
  rw [div_eq_mul_inv, ← mulHeight₁_inv (a i)]
  exact mulHeight₁_mul_le _ _

#print axioms evertse_ratio
end Q475

