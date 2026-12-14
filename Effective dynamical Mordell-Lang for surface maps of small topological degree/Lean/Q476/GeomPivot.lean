import Mathlib
import Q476.GeomPivotBasis

/-!
# Q476. A finite set of obstructions to standard monomials

The monomial order compares exponents within one graded piece.
Divisibility uses the coordinatewise partial order on exponents.
Translation preserves the first comparison and therefore makes the
nonstandard exponents upward closed in the second order.
-/

namespace Q476.GeomPivot

open Q476.GeomPivotBasis

variable {σ Γ A : Type*} [AddCommMonoid Γ] [CommRing A]

section Translation

variable (K : Type*) [Field K] [Algebra K A]

/-- Multiplication by a fixed algebra element transports linear relations. -/
theorem mul_mem_span {s t : Set A} {z : A} (c : A)
    (h : ∀ x ∈ s, x * c ∈ t) (hz : z ∈ Submodule.span K s) :
    z * c ∈ Submodule.span K t := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (h x hx)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a hx

variable (m : MonomialOrder σ) (deg : (σ →₀ ℕ) →+ Γ) (v : (σ →₀ ℕ) → A)
    (hv : ∀ a b, v (a + b) = v a * v b)

include hv in
/-- Translate all terms of a homogeneous relation by the same exponent. -/
theorem nonstandard_add {a : σ →₀ ℕ}
    (ha : ¬ standard K m.toSyn deg v a) (b : σ →₀ ℕ) :
    ¬ standard K m.toSyn deg v (a + b) := by
  classical
  unfold standard at ha ⊢
  apply not_not.mpr
  rw [hv a b]
  refine mul_mem_span K (v b) ?_ (not_not.mp ha)
  rintro _ ⟨f, ⟨hf, hlt⟩, rfl⟩
  refine ⟨f + b, ⟨?_, ?_⟩, hv f b⟩
  · rw [map_add, map_add, hf]
  · rw [map_add, map_add]
    exact add_lt_add_left hlt _

include hv in
theorem nonstandard_mono {a b : σ →₀ ℕ}
    (ha : ¬ standard K m.toSyn deg v a) (hab : a ≤ b) :
    ¬ standard K m.toSyn deg v b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hab
  exact nonstandard_add K m deg v hv ha c

end Translation

/-- Dickson's lemma in the form needed here. The product of finitely many
copies of the natural numbers has a well-quasi-order. The minimal elements
of an upward closed set form a finite antichain generating the entire set. -/
theorem finite_minimal_generators [Finite σ] (P : (σ →₀ ℕ) → Prop)
    (hP : ∀ a b, P a → a ≤ b → P b) :
    ∃ s : Finset (σ →₀ ℕ), (∀ a, a ∈ s ↔ Minimal P a) ∧
      ∀ e, P e ↔ ∃ a ∈ s, a ≤ e := by
  classical
  letI : WellQuasiOrderedLE (σ →₀ ℕ) := by
    refine ⟨fun f => ?_⟩
    exact wellQuasiOrdered_le (α := σ → ℕ) (fun n i => f n i)
  have hanti : IsAntichain (· ≤ ·) {a | Minimal P a} := by
    intro a ha b hb hne hab
    change Minimal P a at ha
    change Minimal P b at hb
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  have hfinite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  refine ⟨hfinite.toFinset, fun _ => hfinite.mem_toFinset, fun e => ?_⟩
  constructor
  · intro he
    obtain ⟨a, hae, ha⟩ := exists_minimal_le_of_wellFoundedLT P e he
    exact ⟨a, hfinite.mem_toFinset.mpr ha, hae⟩
  · rintro ⟨a, ha, hae⟩
    have hmin : Minimal P a := hfinite.mem_toFinset.mp ha
    exact hP _ _ hmin.1 hae

/-- One fixed finite set tests all graded pieces, including empty ones. -/
theorem finite_forbidden (K : Type*) [Field K] [Algebra K A] [Finite σ]
    (m : MonomialOrder σ) (deg : (σ →₀ ℕ) →+ Γ) (v : (σ →₀ ℕ) → A)
    (hv : ∀ a b, v (a + b) = v a * v b) :
    ∃ s : Finset (σ →₀ ℕ), ∀ e,
      standard K m.toSyn deg v e ↔ ∀ a ∈ s, ¬ a ≤ e := by
  classical
  obtain ⟨s, _, hs⟩ := finite_minimal_generators
    (fun a => ¬ standard K m.toSyn deg v a)
    (fun _ _ ha hab => nonstandard_mono K m deg v hv ha hab)
  refine ⟨s, fun e => ⟨?_, ?_⟩⟩
  · exact fun he a ha hae => ((hs e).mpr ⟨a, ha, hae⟩) he
  · intro h
    by_contra he
    obtain ⟨a, ha, hae⟩ := (hs e).mp he
    exact h a ha hae

end Q476.GeomPivot
