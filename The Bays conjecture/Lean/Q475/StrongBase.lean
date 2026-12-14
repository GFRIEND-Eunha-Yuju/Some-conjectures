import Mathlib

noncomputable section
open scoped Classical

namespace Q475

def rationalSpan (s : Finset ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (s : Set ℂ)

def graphField (s : Finset ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((s : Set ℂ) ∪ Complex.exp '' (s : Set ℂ))

def graphDegree (s : Finset ℂ) : ℕ := (Algebra.trdeg ℚ (graphField s)).toNat

def graphRank (s : Finset ℂ) : ℕ := Module.finrank ℚ (rationalSpan s)

/-- Schanuel's inequality in the finite-set formulation. -/
def Schanuel : Prop := ∀ s : Finset ℂ, graphRank s ≤ graphDegree s

/-- Relative predimension is written without subtraction. Each finite extension
is represented by adjoining finitely many points of the exponential graph. -/
def StrongBase (s : Finset ℂ) : Prop :=
  (2 * Real.pi * Complex.I : ℂ) ∈ rationalSpan s ∧
  ∀ t : Finset ℂ, s ⊆ t →
    graphDegree s + graphRank t ≤ graphDegree t + graphRank s

theorem StrongBase.relative {s : Finset ℂ} (hs : StrongBase s) (t : Finset ℂ) :
    graphRank (s ∪ t) - graphRank s ≤ graphDegree (s ∪ t) - graphDegree s := by
  have h := hs.2 (s ∪ t) Finset.subset_union_left
  omega

/-- Simultaneously include an arbitrary old base and all requested coefficients. -/
theorem strong_extension (hSC : Schanuel) (Γ : Submodule ℚ ℂ)
    (hΓ : Γ.FG) (params : Finset ℂ) :
    ∃ s : Finset ℂ, Γ ≤ rationalSpan s ∧ params ⊆ s ∧ StrongBase s := by
  obtain ⟨old, hold⟩ := hΓ
  let start : Finset ℂ := insert (2 * Real.pi * Complex.I : ℂ) (old ∪ params)
  let attainable (d : ℕ) : Prop :=
    ∃ s : Finset ℂ, start ⊆ s ∧ graphDegree s - graphRank s = d
  have hex : ∃ d, attainable d := ⟨_, start, Finset.Subset.refl _, rfl⟩
  obtain ⟨s, hs, hd⟩ := Nat.find_spec hex
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · rw [← hold]
    apply Submodule.span_mono
    intro z hz
    exact hs (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  · intro z hz
    exact hs (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
  · exact Submodule.subset_span (hs (Finset.mem_insert_self _ _))
  · intro t ht
    have hmin : Nat.find hex ≤ graphDegree t - graphRank t :=
      Nat.find_min' hex ⟨t, hs.trans ht, rfl⟩
    have h1 := hSC s
    have h2 := hSC t
    omega

end Q475
