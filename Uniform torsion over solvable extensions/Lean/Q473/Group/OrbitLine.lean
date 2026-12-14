import Mathlib
import Q473.Group.Derived
import Q473.Group.SolvableLine
import Q473.Group.InfiniteLine

/-! # From a derived subgroup fixing a vector to a line in its orbit span -/

namespace Q473.GroupTheory

variable {G K V : Type*} [Group G] [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private def orbitImageRepresentation (ρ : G →* (V ≃ₗ[K] V)) (v : V) :
    (orbitSpanAction ρ v).range →* Module.End K (orbitSpan ρ v) where
  toFun g := g.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The ambient group need not itself be solvable. -/
theorem finiteIndex_eigenline_of_derived_fix
    (ρ : G →* (V ≃ₗ[K] V)) (v : V) (hv : v ≠ 0) (h : ℕ)
    (hfix : ∀ g ∈ Subgroup.derivedSeries G h, ρ g v = v) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ w : V, w ≠ 0 ∧ w ∈ orbitSpan ρ v ∧
      ∀ g ∈ H, ∃ a : K, ρ g w = a • w := by
  letI : Nontrivial (orbitSpan ρ v) :=
    Submodule.nontrivial_iff_ne_bot.mpr (orbitSpan_ne_bot ρ v hv)
  letI := isSolvable_orbitSpanAction_range ρ v h hfix
  obtain ⟨S, hS, w, hw, hline⟩ :=
    exists_finiteIndex_eigenline_of_solvable (orbitImageRepresentation ρ v)
  refine ⟨S.comap (orbitSpanAction ρ v).rangeRestrict, ?_, w,
    fun hz => hw (Subtype.ext hz), w.property, ?_⟩
  · rw [Subgroup.finiteIndex_iff,
      S.index_comap_of_surjective (orbitSpanAction ρ v).rangeRestrict_surjective]
    exact hS.index_ne_zero
  · intro g hg
    obtain ⟨a, ha⟩ := hline ((orbitSpanAction ρ v).rangeRestrict g) hg
    exact ⟨a, congrArg (fun x : orbitSpan ρ v => (x : V)) ha⟩

/-- For a finite image on the orbit span the index bound depends only on
the ambient dimension, regardless of the derived length. -/
theorem bounded_eigenline_of_derived_fix
    (ρ : G →* (V ≃ₗ[K] V)) (v : V) (hv : v ≠ 0) (h : ℕ)
    [Finite (orbitSpanAction ρ v).range]
    (hfix : ∀ g ∈ Subgroup.derivedSeries G h, ρ g v = v)
    (n : ℕ) (hdim : Module.finrank K V ≤ n) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ solvableLineBound n ∧
      ∃ w : V, w ≠ 0 ∧ w ∈ orbitSpan ρ v ∧ ∀ g ∈ H, ∃ a : K, ρ g w = a • w := by
  letI : Nontrivial (orbitSpan ρ v) :=
    Submodule.nontrivial_iff_ne_bot.mpr (orbitSpan_ne_bot ρ v hv)
  letI := isSolvable_orbitSpanAction_range ρ v h hfix
  obtain ⟨S, hS, w, hw, hline⟩ := exists_eigenline_of_solvable n
    (orbitImageRepresentation ρ v) ((Submodule.finrank_le _).trans hdim)
  refine ⟨S.comap (orbitSpanAction ρ v).rangeRestrict, ?_, ?_, w,
    fun hz => hw (Subtype.ext hz), w.property, ?_⟩
  · rw [Subgroup.finiteIndex_iff,
      S.index_comap_of_surjective (orbitSpanAction ρ v).rangeRestrict_surjective]
    exact (inferInstance : S.FiniteIndex).index_ne_zero
  · rw [S.index_comap_of_surjective (orbitSpanAction ρ v).rangeRestrict_surjective]
    exact hS
  · intro g hg
    obtain ⟨a, ha⟩ := hline ((orbitSpanAction ρ v).rangeRestrict g) hg
    exact ⟨a, congrArg (fun x : orbitSpan ρ v => (x : V)) ha⟩

end Q473.GroupTheory
