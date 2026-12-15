import ZeroTableCriterion
import ZeroTableProduct
import Radical

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External
open scoped Classical
namespace ZeroTable

set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000

theorem can_zero_table :
    Can (INPUT n : ℕ, INPUT f : List (MvPolynomial (Fin n) qbar),
      ALL (_ : {x : Fin n → qbar | ∀ p ∈ f, aeval x p = 0}.Finite),
      FIND l : List (Fin n → qbar),
        l.Nodup ∧ ∀ x, x ∈ l ↔ ∀ p ∈ f, aeval x p = 0) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  eff_intro n f hf
  eff_have hj : getE (Ideal.span {p | p ∈ f}).radical
  · eff
  eff_obtain g hg := hj
  change Ideal.span {p | p ∈ g} = (Ideal.span {p | p ∈ f}).radical at hg
  eff_obtain l hl : FIND l : List (Fin n → qbar),
      l.Nodup ∧ (∀ x ∈ l, ∀ p ∈ f, aeval x p = 0) ∧
      ∀ i : Fin l.length → Fin n,
        (∏ j, (X (i j) - C (l.get j (i j)))) ∈ Ideal.span {p | p ∈ g}
  · eff_search
    · refine ⟨hf.toFinset.toList, Finset.nodup_toList _, ?_, ?_⟩
      · intro x hx
        simpa using hx
      · rw [hg, covers_iff]
        intro x hx
        simpa using hx
    · eff
    · eff
  eff_use l
  · eff
  have hc := hl.2.2
  rw [hg, covers_iff] at hc
  exact ⟨hl.1, fun x => ⟨hl.2.1 x, hc x⟩⟩

#print axioms can_zero_table
end ZeroTable


