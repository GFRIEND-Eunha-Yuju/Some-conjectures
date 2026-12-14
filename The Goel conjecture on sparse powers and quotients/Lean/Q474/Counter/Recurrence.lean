import Q474.Counter.Coordinates
import Q474.Counter.GaloisSquarefree
import Q474.Counter.NumberFieldTorsion
import Q474.Counter.RootCoefficients
import Q474.Counter.RootEvaluation
import Q474.Counter.RootExpansion

/-! The algebraic part of Section 7, starting directly from the recurrence. -/

namespace Q474.Counter

open Polynomial NumberField

variable {K : Type*} [Field K] [NumberField K] {f : ℚ[X]} [IsSplittingField ℚ K f]

set_option synthInstance.maxSize 1500 in
/-- Each progression is represented by a squarefree form with exactly
as many terms as the degree of the irreducible polynomial. -/
theorem recurrence_forms (hf : Irreducible f) (hd : 1 < f.natDegree)
    (hnt : ∀ i j : f.rootSet K, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j))
    (u : ℕ → ℤ) (hu : ∃ n, u n ≠ 0)
    (hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * (u (n + i) : ℚ) = 0) :
    let b := splittingRootUnit (K := K) hf hd
    let w := NumberField.Units.torsionOrder K
    ∃ c : f.rootSet K → K, (∀ i, c i ≠ 0) ∧
      (∀ n : ℕ, (u n : K) = ∑ i, c i * (b i : K) ^ n) ∧
      ∀ r : ℕ, let F := rootForm (powerGenerator b w) (fun i => c i * (b i : K) ^ r)
               F.coeff.support.card = f.natDegree ∧ Squarefree F ∧
                 ∀ m, rootEval (powerGroup b w).subtype m F = (u (w * m + r) : K) := by
  classical
  letI : Normal ℚ K := Normal.of_isSplittingField f
  let b := splittingRootUnit (K := K) hf hd
  let w := NumberField.Units.torsionOrder K
  have hw : 0 < w := NumberField.Units.torsionOrder_pos K
  have hb := splittingRootUnit_isRoot (K := K) hf hd
  have hall := splittingRootUnit_complete (K := K) hf hd
  obtain ⟨c, hexp⟩ := rootFamily_expansion hf b hb hall hnt u
    (recurrence_map_rat (K := K) (f := f) u hrec)
  have hc := rootFamily_coeff_ne_zero hf b hb hall hnt c u hu hexp
  have ht := powerGroup_torsionFree b w hw (torsionOrder_kills (K := K))
  obtain ⟨k, coord, sep⟩ :=
    exists_separating_coordinates (powerGenerator b w) (powerGroup_generated b w) ht
  have hcard : 1 < Fintype.card (f.rootSet K) := by
    rw [splitting_rootSet_card (K := K) hf]
    exact hd
  have hi := rootFamily_index_injective b hnt hw (powerGroup b w).subtype
    (powerGenerator b w) (powerGenerator_apply b w)
  refine ⟨c, hc, hexp, ?_⟩
  intro r
  have hcoeff (i : f.rootSet K) : c i * (b i : K) ^ r ≠ 0 :=
    mul_ne_zero (hc i) (pow_ne_zero _ (b i).ne_zero)
  refine ⟨(rootForm_card hi hcoeff).trans (splitting_rootSet_card (K := K) hf), ?_, ?_⟩
  · exact rootForm_squarefree hf b hb hall hnt hw (powerGroup b w).subtype
      Subtype.val_injective (powerGenerator b w) (powerGenerator_apply b w)
      (powerGroup_generated b w) coord sep hcard hcoeff
  · intro m
    exact (rootEval_rootForm (powerGroup b w).subtype (powerGenerator b w) b c w r
      (powerGenerator_apply b w) m).trans (hexp _).symm

end Q474.Counter
