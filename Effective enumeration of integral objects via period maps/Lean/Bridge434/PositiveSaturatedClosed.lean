import PositiveNode

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External

namespace Positive

set_option synthInstance.maxSize 2400
set_option maxHeartbeats 4000000

theorem eqns_of_vanishing {k : ℕ} (Z : Set (Fin k → qbar))
    (h : ∀ x, x ∉ Z → ∃ p : MvPolynomial (Fin k) qbar,
      (∀ y ∈ Z, aeval y p = 0) ∧ aeval x p ≠ 0) :
    ∃ g : Eqns k, points g = Z := by
  classical
  obtain ⟨s, hs⟩ := (vanishingIdeal qbar Z).fg_of_isNoetherianRing
  change Ideal.span (↑s : Set (MvPolynomial (Fin k) qbar)) = vanishingIdeal qbar Z at hs
  refine ⟨s.toList, Set.ext fun x => ⟨?_, ?_⟩⟩
  · intro hx
    by_contra hn
    obtain ⟨p, hp, hne⟩ := h x hn
    have he : vanishingIdeal qbar Z ≤ RingHom.ker (aeval x) := by
      rw [← hs]
      exact Ideal.span_le.mpr fun q hq => hx q (Finset.mem_toList.mpr hq)
    exact hne (he (mem_vanishingIdeal_iff.mpr hp))
  · intro hx p hp
    have hm : p ∈ vanishingIdeal qbar Z := by
      rw [← hs]
      exact Ideal.subset_span (Finset.mem_toList.mp hp)
    exact mem_vanishingIdeal_iff.mp hm x hx

#print axioms eqns_of_vanishing
end Positive
