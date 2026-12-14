import Q474.Decision.ContentTransfer
import Q474.Decision.SeriesDescent

namespace Q474.Decision.FieldCode

open Q474.Arithmetic Q474.Arithmetic.StackField

theorem pair_denominator_bound {input : QuotientInput} (p : CodedPair.{0} input)
    (r : ℕ) (h : clearedTerms (decodedTerms p.G) 1 r ≠ []) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, evalTermList (clearedTerms (decodedTerms p.G) 1 r) m ≠ 0 := by
  obtain ⟨v,G,hG,hg0,hg⟩ := positive_series p.hg
  obtain ⟨_,_,hzero⟩ := original_zero_classes p.hgen p.ha p.hr Nat.zero_lt_one hG hg0
  have hw : 0 < autoStep input.1 1 := (autoStep_spec p.hgen p.hr Nat.zero_lt_one).1
  have he (m : ℕ) (hm : 0 < m) :
      evalTermList (clearedTerms (decodedTerms p.G) 1 r) m =
        seriesValue G (autoStep input.1 1 * m + r) := by
    rw [clearedTerms_eval _ _ _ _ hm, decodedTerms_eval,
      ← automatic_step_eq p.hgen p.hr, hg _ (Nat.add_pos_left (Nat.mul_pos hw hm) _)]
  rcases hzero r with ⟨_,hz⟩ | ⟨_,b,hb⟩
  · exfalso
    apply h
    unfold clearedTerms
    apply (reducedTerms_nil _ 1).mpr
    intro m hm
    have hm' : 0 < m := (le_max_left 1 1).trans hm
    rw [← reducedTerms_eval _ _ hm']
    exact (he m hm').trans (hz m hm')
  · refine ⟨b + 1, Nat.succ_pos _, fun m hm => ?_⟩
    rw [he m ((Nat.succ_pos b).trans_le hm)]
    exact hb m hm

end Q474.Decision.FieldCode
