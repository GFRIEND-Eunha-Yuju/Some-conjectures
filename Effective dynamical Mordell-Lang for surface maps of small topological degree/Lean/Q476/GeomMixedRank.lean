import Mathlib
import Q476.GeomRankCompression

/-!
# Q476. Projection multiplicity from a finite family spanning the generic fibre

Choose an F-basis among the hidden generators. The coordinates of every
generator in this basis form a single finite set. Clearing that set once
gives a shift independent of the visible degree.
-/

namespace Q476.GeomMixedRank

open GeomRankCompression

variable {K E I : Type*} [Field K] [Field E] [Algebra K E]

/-- A basis selected from the family gives a common shift for all degrees. -/
theorem finrank_bounds_of_basis (U : ℕ → Submodule K E)
    [∀ n, FiniteDimensional K (U n)] (F : IntermediateField K E)
    (a : I → E) [Fintype I] {J : Type*} (b : Module.Basis J F E)
    (selected : Set.range b ⊆ Set.range a)
    (visible : ∀ n, ∀ x ∈ U n, x ∈ F)
    (products : ∀ n m, ∀ x ∈ U n, ∀ y ∈ U m, x * y ∈ U (n + m))
    (denominators : ∀ s : Finset F, ∃ (u : E) (c : ℕ),
      u ≠ 0 ∧ ∀ x ∈ s, u * (x : E) ∈ U c) :
    ∃ c : ℕ, ∀ n : ℕ,
      Module.finrank F E * Module.finrank K (U n) ≤ Module.finrank K (mixedSpan (U n) a) ∧
      Module.finrank K (mixedSpan (U n) a) ≤
        Module.finrank F E * Module.finrank K (U (n + c)) := by
  classical
  letI : Fintype (Set.range a) := (Set.finite_range a).fintype
  letI : Fintype J := Fintype.ofInjective
    (fun j => (⟨b j, selected (Set.mem_range_self j)⟩ : Set.range a))
    (by
      intro j k h
      exact b.injective (congrArg (fun z : Set.range a => z.val) h))
  let coeff : I × J → F := fun ij => b.repr (a ij.1) ij.2
  obtain ⟨u, c, hu, hc⟩ := denominators (Finset.univ.image coeff)
  have belongs (i : I) (j : J) : u * (coeff (i, j) : E) ∈ U c :=
    hc _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have clears (i : I) : u * a i = ∑ j, (u * (coeff (i, j) : E)) * b j := by
    have expansion : (∑ j, (coeff (i, j) : E) * b j) = a i := by
      have h := b.sum_repr (a i)
      simp only [Algebra.smul_def] at h
      exact h
    calc
      _ = u * ∑ j, (coeff (i, j) : E) * b j := congrArg (fun z => u * z) expansion.symm
      _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]
  refine ⟨c, ?_⟩
  intro n
  rw [Module.finrank_eq_card_basis b]
  exact GeomRankCompression.finrank_bounds U F.toSubfield a b u
    (fun i j => u * (coeff (i, j) : E)) c visible b.linearIndependent
    (fun j => selected (Set.mem_range_self j)) hu clears belongs products n

/-- The multiplicity is the degree of the extension of visible function fields.
Finite dimensionality over F follows already from the finite spanning family. -/
theorem finrank_bounds (U : ℕ → Submodule K E) [∀ n, FiniteDimensional K (U n)]
    (F : IntermediateField K E) (a : I → E) [Fintype I]
    (visible : ∀ n, ∀ x ∈ U n, x ∈ F)
    (products : ∀ n m, ∀ x ∈ U n, ∀ y ∈ U m, x * y ∈ U (n + m))
    (spans : Submodule.span F (Set.range a) = ⊤)
    (denominators : ∀ s : Finset F, ∃ (u : E) (c : ℕ),
      u ≠ 0 ∧ ∀ x ∈ s, u * (x : E) ∈ U c) :
    ∃ c : ℕ, ∀ n : ℕ,
      Module.finrank F E * Module.finrank K (U n) ≤ Module.finrank K (mixedSpan (U n) a) ∧
      Module.finrank K (mixedSpan (U n) a) ≤
        Module.finrank F E * Module.finrank K (U (n + c)) :=
  finrank_bounds_of_basis U F a (Module.Basis.ofSpan spans.ge)
    (Module.Basis.ofSpan_subset spans.ge) visible products denominators

/-- Intrinsic version for a hidden graded piece V. Its K-basis still spans
the full function field over F, and multiplication gives the mixed span. -/
theorem finrank_bounds_product (U : ℕ → Submodule K E) [∀ n, FiniteDimensional K (U n)]
    (F : IntermediateField K E) (V : Submodule K E) [FiniteDimensional K V]
    (visible : ∀ n, ∀ x ∈ U n, x ∈ F)
    (products : ∀ n m, ∀ x ∈ U n, ∀ y ∈ U m, x * y ∈ U (n + m))
    (spans : Submodule.span F (V : Set E) = ⊤)
    (denominators : ∀ s : Finset F, ∃ (u : E) (c : ℕ),
      u ≠ 0 ∧ ∀ x ∈ s, u * (x : E) ∈ U c) :
    ∃ c : ℕ, ∀ n : ℕ,
      Module.finrank F E * Module.finrank K (U n) ≤ Module.finrank K (U n * V) ∧
      Module.finrank K (U n * V) ≤ Module.finrank F E * Module.finrank K (U (n + c)) := by
  classical
  let b := Module.finBasis K V
  let a : Fin (Module.finrank K V) → E := fun i => (b i).val
  have expansion (y : E) (hy : y ∈ V) :
      (∑ i, b.repr ⟨y, hy⟩ i • a i) = y := by
    have h := congrArg V.subtype (b.sum_repr ⟨y, hy⟩)
    simp only [map_sum, map_smul] at h
    change (∑ i, b.repr ⟨y, hy⟩ i • V.subtype (b i)) = V.subtype ⟨y, hy⟩
    exact h
  have spans' : Submodule.span F (Set.range a) = ⊤ := by
    apply top_unique
    rw [← spans]
    apply Submodule.span_le.mpr
    intro y hy
    rw [← expansion y hy]
    apply Submodule.sum_mem
    intro i _
    have mem : a i ∈ Submodule.span F (Set.range a) :=
      Submodule.subset_span (Set.mem_range_self i)
    exact ((Submodule.span F (Set.range a)).restrictScalars K).smul_mem _ mem
  have mixed (n : ℕ) : mixedSpan (U n) a = U n * V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, x, hx, rfl⟩
      exact Submodule.mul_mem_mul hx (b i).property
    · apply Submodule.mul_le.mpr
      intro x hx y hy
      rw [← expansion y hy, Finset.mul_sum]
      apply Submodule.sum_mem
      intro i _
      rw [mul_smul_comm]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i, x, hx, rfl⟩
  obtain ⟨c, bounds⟩ := finrank_bounds U F a visible products spans' denominators
  refine ⟨c, fun n => ?_⟩
  rw [← mixed n]
  exact bounds n

end Q476.GeomMixedRank
