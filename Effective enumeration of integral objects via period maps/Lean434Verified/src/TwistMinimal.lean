import TwistEnumeration
import TwistGauge
import CechGaugeRelation
open AlgebraicGeometry CategoryTheory Q478.External
open OAI.NumberTheory.Transcendence.Effective
namespace Bridge434.Cech
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

def minimalRow {k : ℕ} (R : Fin k → Fin k → Prop) (i : Fin k) : Prop :=
  ∀ j, R i j → i ≤ j

theorem unique_minimal {k : ℕ} {R : Fin k → Fin k → Prop} (h : Equivalence R) (i : Fin k) :
    ∃! j, minimalRow R j ∧ R i j := by
  classical
  let s := Finset.univ.filter (R i)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.refl i⟩⟩
  have hi : R i (s.min' hs) := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have le (j : Fin k) (hj : R i j) : s.min' hs ≤ j :=
    s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨s.min' hs, ⟨fun j hj => le j (h.trans hi hj), hi⟩, ?_⟩
  rintro j ⟨hm,hj⟩
  exact le_antisymm (hm _ (h.trans (h.symm hj) hi)) (le j hj)

theorem can_minimal_rows :
    Can (INPUT k : ℕ, INPUT R : Fin k → Fin k → Prop,
      SOME (m : ℕ) (g : Fin m ≃ Subtype (minimalRow R)),
        getE m ∧ₑ getE (fun i => (g i).val)) := by
  eff_intro k R
  eff_have hm : getE (minimalRow R)
  · eff_intro i
    unfold minimalRow
    eff
  eff_obtain m g := can_equiv_fin (Subtype (minimalRow R))
  · eff
  eff_use m
  eff_use g
  eff_split
  · eff
  · eff

#print axioms unique_minimal
#print axioms can_minimal_rows
end Bridge434.Cech
