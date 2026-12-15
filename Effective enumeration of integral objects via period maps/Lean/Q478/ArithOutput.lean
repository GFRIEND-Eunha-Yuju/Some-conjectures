import Q478.ArithReduction
import Mathlib.Topology.Basic
import Mathlib.Algebra.BigOperators.Finprod

namespace Q478.Arith

/-- For the homogeneous unit equation there are no finite hits. -/
theorem unit_contact_count {Place : Type*} (hit : Place → Prop) [DecidablePred hit]
    (noHit : ∀ w, ¬ hit w) (weight : Place → ℝ) (degree : ℕ) :
    (∑ᶠ w, if hit w then weight w else 0) / degree = 0 := by
  simp [noHit]

/-- A returned index for a nonempty singleton patch list has no ambiguity. -/
theorem singleton_patch {Patch : Type*} (a b : Patch) (i : ℕ)
    (h : [a][i]? = some b) : i = 0 ∧ a = b := by
  cases i with
  | zero => simpa using h
  | succ i => simp at h

/-- The solver's output is interpreted by the original patch, even when the
patch used in its specification was only existentially quantified. -/
theorem decode_single_patch {Patch Poly X : Type*} [TopologicalSpace X]
    (a : Patch) (outside : Patch → Poly → Set X) (cut : ℕ × Poly)
    (rational : Set X) (height : X → ℝ)
    (disc : ℤ) (degree : ℕ) (hd : disc ≠ 0) (hn : 0 < degree)
    (solved : ∃ b, [a][cut.1]? = some b ∧
      IsClosed (outside b cut.2)ᶜ ∧ (outside b cut.2)ᶜ ≠ Set.univ ∧
      ∀ x ∈ rational, x ∉ (outside b cut.2)ᶜ →
        height x ≤ 0 + Real.log |(disc : ℝ)| / degree + 1 * height x +
          (prescribedConstant disc : ℝ)) :
    cut.1 = 0 ∧ IsClosed (outside a cut.2)ᶜ ∧
      (outside a cut.2)ᶜ ≠ Set.univ ∧ rational ⊆ (outside a cut.2)ᶜ := by
  obtain ⟨b, hb, hc, hp, hi⟩ := solved
  obtain ⟨hidx, rfl⟩ := singleton_patch a b cut.1 hb
  exact ⟨hidx, hc, hp, rational_points_in_cut _ _ _ _ hd hn height hi⟩

end Q478.Arith
