import Mathlib.RingTheory.Nullstellensatz

namespace ZeroTable
open MvPolynomial

theorem covers_iff {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : List (MvPolynomial (Fin n) K)) (l : List (Fin n → K)) :
    (∀ i : Fin l.length → Fin n,
      (∏ j, (X (i j) - C (l.get j (i j)))) ∈ (Ideal.span {p | p ∈ f}).radical) ↔
    ∀ x : Fin n → K, (∀ p ∈ f, aeval x p = 0) → x ∈ l := by
  classical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) (Ideal.span {p | p ∈ f})]
  constructor
  · intro h x hx
    by_contra hxl
    have sep : ∀ j : Fin l.length, ∃ k, x k ≠ l.get j k := by
      intro j
      by_contra! he
      apply hxl
      rw [show x = l.get j from funext he]
      exact l.get_mem j
    choose i hi using sep
    have hk : Ideal.span {p | p ∈ f} ≤ RingHom.ker (aeval x) :=
      Ideal.span_le.mpr (fun p hp => hx p hp)
    have hz := mem_vanishingIdeal_iff.mp (h i) x
      (mem_zeroLocus_iff.mpr (fun p hp => hk hp))
    rw [map_prod] at hz
    refine (Finset.prod_ne_zero_iff.mpr ?_) hz
    intro j _
    simpa using sub_ne_zero.mpr (hi j)
  · intro h i
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have hm := h x (fun p hp => mem_zeroLocus_iff.mp hx p (Ideal.subset_span hp))
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hj]
    simp

end ZeroTable

