import Q474.Decision.PairBound
import Q474.Decision.DenominatorBound

namespace Q474.Decision.FieldCode

open Q474.Arithmetic Q474.Arithmetic.StackField OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain

/-- A common cutoff for every residue, including a vanishing denominator.
    The multiplier test uses the monic content of the merged denominator. -/
theorem pair_cuts {input : QuotientInput} (p : CodedPair.{0} input)
    (S : Set (FinPlace p.K)) (hS : S.Finite) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ r < autoStep input.1 1,
      NondivisionBound S (clearedTerms (decodedTerms p.F) 1 r)
        (clearedTerms (decodedTerms p.G) 1 r) M ∧
      (clearedTerms (decodedTerms p.G) 1 r ≠ [] → ∀ m ≥ M,
        evalTermList (clearedTerms (decodedTerms p.G) 1 r) m ≠ 0) := by
  classical
  let w := autoStep input.1 1
  have hd (r : Fin w) : ∃ B : ℕ, clearedTerms (decodedTerms p.G) 1 r.val ≠ [] →
      ∀ m ≥ B, evalTermList (clearedTerms (decodedTerms p.G) 1 r.val) m ≠ 0 := by
    by_cases h : clearedTerms (decodedTerms p.G) 1 r.val ≠ []
    · obtain ⟨B,_,hB⟩ := pair_denominator_bound p _ h
      exact ⟨B,fun _ => hB⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose b hb using hd
  choose c _hcpos hc using fun r : Fin w => pair_nondivision_bound p S hS r.val
  let M := (Finset.univ.sup fun r : Fin w => max (b r) (c r)) + 1
  refine ⟨M, Nat.succ_pos _, fun r hr => ?_⟩
  let i : Fin w := ⟨r, hr⟩
  have hi : max (b i) (c i) ≤ M :=
    (Finset.le_sup (f := fun j => max (b j) (c j)) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  exact ⟨fun h m hm ht => (hc i h m hm ht).trans_le ((le_max_right _ _).trans hi),
    fun h m hm => hb i h m (((le_max_left _ _).trans hi).trans hm)⟩

theorem rejected_classes {input : QuotientInput} (p : CodedPair.{0} input)
    (z : 𝓞 p.K) (hz : Represents p.a input.2.1 (z : p.K)) (hz0 : z ≠ 0) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ r < autoStep input.1 1, ∀ v : ContentCode,
      EncodedContent p r v → v.1 ≠ 2 →
      ∃ l, rejectedList (input,r,M) = Part.some l ∧
        ∀ m, m ∈ l ↔ quotientTruth (placeSupport z) p.F p.G (autoStep input.1 1 * m + r) := by
  obtain ⟨M,hM,h⟩ := pair_cuts p (placeSupport z) (placeSupport_finite hz0)
  exact ⟨M,hM,fun r hr _ hv ht => rejectedList_correct p z hz r M hM hv ht (h r hr).1⟩

end Q474.Decision.FieldCode
