import Q474.Counter.QuarticComplete
import Q474.Counter.QuarticIrreducible
import Q474.Counter.QuarticSeparation
import Q474.Counter.QuarticPlaces
import Q474.Counter.VariableRecurrence
import Q474.Counter.QuarticPower

/-! Check the quartic example against the hypotheses of the variable-exponent theorem. -/

namespace Q474.Counter
open Polynomial NumberField

theorem quartic_degree_gt_one : 1 < (X ^ 4 + X + 1 : ℚ[X]).natDegree := by
  rw [quartic_natDegree]
  decide

theorem quartic_recurrence (n : ℕ) :
    ∑ i ∈ Finset.range ((X ^ 4 + X + 1 : ℚ[X]).natDegree + 1),
      (X ^ 4 + X + 1 : ℚ[X]).coeff i * (quarticTerm (n + i) : ℚ) = 0 := by
  rw [quartic_natDegree]
  norm_num [Finset.sum_range_succ, coeff_X_pow, coeff_X, coeff_one, quartic_step]
  <;> ring

variable {K : Type*} [Field K] [NumberField K]
  [IsSplittingField ℚ K (X ^ 4 + X + 1 : ℚ[X])]

theorem quartic_nondegenerate (φ : K →+* ℂ) :
    ∀ i j : (X ^ 4 + X + 1 : ℚ[X]).rootSet K, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit quartic_irreducible quartic_degree_gt_one i /
        splittingRootUnit quartic_irreducible quartic_degree_gt_one j) := by
  letI : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field quartic_irreducible.separable
  let b := splittingRootUnit (K := K) quartic_irreducible quartic_degree_gt_one
  have hroot (i) : (b i : K) ^ 4 + (b i : K) + 1 = 0 := by
    have hi := splittingRootUnit_isRoot quartic_irreducible quartic_degree_gt_one i
    simpa [IsRoot.def, b] using hi
  intro i j hne
  have hab : b i ≠ b j :=
    (splittingRootUnit_injective quartic_irreducible quartic_degree_gt_one).ne hne
  obtain ⟨c, d, he⟩ := quartic_complete (IsSplittingField.splits K _)
    (hroot i) (hroot j) (fun h => hab (Units.ext h))
  exact quartic_nontorsion_pair φ (b i) (b j) c d hab he

theorem quartic_forms (φ : K →+* ℂ) :
    let b := splittingRootUnit (K := K) quartic_irreducible quartic_degree_gt_one
    let w := NumberField.Units.torsionOrder K
    ∃ c : (X ^ 4 + X + 1 : ℚ[X]).rootSet K → K, (∀ i, c i ≠ 0) ∧
      (∀ n : ℕ, (quarticTerm n : K) = ∑ i, c i * (b i : K) ^ n) ∧
      ∀ r : ℕ, let F := rootForm (powerGenerator b w) (fun i => c i * (b i : K) ^ r)
               F.coeff.support.card = 4 ∧ Squarefree F ∧
                 ∀ m, rootEval (powerGroup b w).subtype m F = (quarticTerm (w * m + r) : K) := by
  have h := recurrence_forms quartic_irreducible quartic_degree_gt_one
    (quartic_nondegenerate φ) quarticTerm ⟨0, by decide⟩ quartic_recurrence
  simpa only [quartic_natDegree] using h

end Q474.Counter
