import Mathlib

/-!
Section 3 of Q472. The number field construction supplies a finite family
of weights linearly independent over the coefficient field. The weighted
sum then encodes vectors and reflects every zero subsum, including the
minimal blocks to which the scalar height estimate is applied.
-/

namespace Q472.Pairing.Encoding

open scoped BigOperators

section Weighted

variable (K : Type*) [Field K] {κ W : Type*} [Fintype κ]
  [AddCommGroup W] [Module K W]

/-- Coordinates are weighted by elements of the extension, viewed as a module. -/
def weightedMap (w : κ → W) : (κ → K) →ₗ[K] W where
  toFun x := ∑ i, x i • w i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Finset.smul_sum, smul_smul]

theorem weightedMap_injective (w : κ → W) (hw : LinearIndependent K w) :
    Function.Injective (weightedMap K w) := by
  intro x y h
  have hzero : weightedMap K w (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  exact funext (Fintype.linearIndependent_iff.mp hw (x - y) hzero)

end Weighted

section Subsum

variable {ι V W : Type*} [AddCommGroup V] [AddCommGroup W]
  (φ : V →+ W) (hφ : Function.Injective φ) (f : ι → V) (s : Finset ι)

include hφ

theorem sum_zero_iff :
    (∑ i ∈ s, φ (f i)) = 0 ↔ (∑ i ∈ s, f i) = 0 := by
  rw [← map_sum φ f s]
  exact ⟨fun h => hφ (h.trans (map_zero φ).symm), fun h => by rw [h, map_zero]⟩

theorem no_proper_zero_iff :
    (∀ t : Finset ι, t ⊆ s → t.Nonempty → (∑ i ∈ t, φ (f i)) = 0 → t = s) ↔
    (∀ t : Finset ι, t ⊆ s → t.Nonempty → (∑ i ∈ t, f i) = 0 → t = s) := by
  constructor
  · intro h t ht hne hz
    exact h t ht hne ((sum_zero_iff φ hφ f t).mpr hz)
  · intro h t ht hne hz
    exact h t ht hne ((sum_zero_iff φ hφ f t).mp hz)

theorem minimal_zero_iff :
    (s.Nonempty ∧ (∑ i ∈ s, φ (f i)) = 0 ∧
      ∀ t : Finset ι, t ⊆ s → t.Nonempty → (∑ i ∈ t, φ (f i)) = 0 → t = s) ↔
    (s.Nonempty ∧ (∑ i ∈ s, f i) = 0 ∧
      ∀ t : Finset ι, t ⊆ s → t.Nonempty → (∑ i ∈ t, f i) = 0 → t = s) := by
  rw [sum_zero_iff φ hφ f s, no_proper_zero_iff φ hφ f s]

end Subsum

end Q472.Pairing.Encoding
