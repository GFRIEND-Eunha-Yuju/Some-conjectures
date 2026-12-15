import PositiveSmoothTest

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective Q478.External MvPolynomial

namespace Positive
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def HomogeneousTest {K : Type} [Field K] (α : K) (q : EqProjective) : Prop :=
  ∀ p ∈ q.2.map (fun p => p.val α q.1), ∃ d, p.IsHomogeneous d

theorem homogeneous_support_iff {K : Type} [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) :
    (∃ d, p.IsHomogeneous d) ↔
      ∀ a ∈ p.support, ∀ b ∈ p.support, (∑ i, a i) = ∑ i, b i := by
  simp only [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  constructor
  · rintro ⟨d,hd⟩ a ha b hb
    exact (hd (mem_support_iff.mp ha)).trans (hd (mem_support_iff.mp hb)).symm
  · intro h
    by_cases hn : p.support.Nonempty
    · obtain ⟨b,hb⟩ := hn
      exact ⟨_, fun a ha => h a (mem_support_iff.mpr ha) b hb⟩
    · exact ⟨0, fun a ha => (hn ⟨a,mem_support_iff.mpr ha⟩).elim⟩

@[effect] theorem can_homogeneous_test :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT α : M, INPUT q : EqProjective, getE (HomogeneousTest α q)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro M _ hM α q
  eff_have hp : getE (q.2.map (fun p => p.val α q.1))
  · unfold Poly.val Coeff.eval
    eff
  simp only [HomogeneousTest, homogeneous_support_iff]
  eff

#print axioms can_homogeneous_test
end
end Positive
