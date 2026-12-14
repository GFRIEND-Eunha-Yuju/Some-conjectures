import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Choose

namespace Q472Jac

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields

/-- Extend a basis of the smaller span inside a prescribed spanning set.
An added coordinate annihilates the smaller span. -/
private theorem exists_adapted_basis {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {s t : Set V} (hst : s ⊆ t)
    (ht : ⊤ ≤ Submodule.span K t) (hs : Submodule.span K s ≠ ⊤) :
    ∃ (I : Type) (_ : Fintype I) (b : Module.Basis I K V) (j : I),
      Set.range b ⊆ t ∧ b j ∉ s ∧ ∀ x ∈ s, b.coord j x = 0 := by
  classical
  obtain ⟨u, hus, hspan, hlin⟩ := exists_linearIndependent K s
  have hi : LinearIndepOn K id u := hlin
  have hut : u ⊆ t := hus.trans hst
  let b := Module.Basis.extendLe hi hut ht
  have hub : u ⊆ Set.range b := Module.Basis.subset_extendLe hi hut ht
  have hj : ∃ j, b j ∉ s := by
    by_contra hn
    apply hs
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact Classical.byContradiction fun h => hn ⟨i, h⟩
  obtain ⟨j, hj⟩ := hj
  have hker : Submodule.span K s ≤ LinearMap.ker (b.coord j) := by
    rw [← hspan, Submodule.span_le]
    intro v hv
    obtain ⟨i, rfl⟩ := hub hv
    have hij : i ≠ j := fun e => hj (e ▸ hus hv)
    rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [Ne.symm hij]
  let := Module.Finite.finite_basis b
  exact ⟨_, Fintype.ofFinite _, b, j, Module.Basis.extendLe_subset hi hut ht, hj,
    fun _ hx => LinearMap.mem_ker.mp (hker (Submodule.subset_span hx))⟩

/-- A logarithmic chart with a distinguished column from the generators and
with the corresponding coordinate vanishing on the subfield. -/
theorem exists_chart_basis {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (E : Subfield K) (xs : List K)
    (hg : IntermediateField.adjoin ℚ {x | x ∈ xs} = ⊤)
    (ht : ∃ x ∈ xs, ¬ IsAlgebraic E x) :
    ∃ (I : Type) (_ : Fintype I) (b : Module.Basis I K Ω[K⁄ℚ]) (f : I → K) (j : I),
      (∀ i, b i = dlog ℚ (f i)) ∧ (∀ i, f i ≠ 0) ∧
      (∀ i, f i ∈ E ∨ f i ∈ xs) ∧ f j ∈ xs ∧ ∀ x ∈ E, b.coord j (dlog ℚ x) = 0 := by
  classical
  have htop : Submodule.span K (dlog ℚ '' {x : K | x ∈ xs}) = ⊤ := by
    rw [span_dlog_eq, ← dSpan_adjoin ℚ {x : K | x ∈ xs}, hg]
    exact dSpan_univ ℚ
  have hproper : Submodule.span K (dlog ℚ '' (E : Set K)) ≠ ⊤ := by
    obtain ⟨x, _, hx⟩ := ht
    have he : Set.range (fun y => dlog ℚ (algebraMap E K y)) =
        dlog ℚ '' (E : Set K) := by
      change Set.range (dlog ℚ ∘ (Subtype.val : ↥(E : Set K) → K)) = _
      rw [Set.range_comp, Subtype.range_coe]
    intro h
    apply hx
    apply (dlog_mem_span_iff (k := ℚ) (K := E) K).mp
    rw [he, h]
    exact Submodule.mem_top
  let t := (E : Set K) ∪ {x : K | x ∈ xs}
  have hst : dlog ℚ '' (E : Set K) ⊆ dlog ℚ '' t := Set.image_mono Set.subset_union_left
  have hsp : ⊤ ≤ Submodule.span K (dlog ℚ '' t) :=
    htop.ge.trans (Submodule.span_mono (Set.image_mono Set.subset_union_right))
  obtain ⟨I, hI, b, j, hb, hj, hzero⟩ := exists_adapted_basis hst hsp hproper
  choose f hf heq using fun i : I => hb (Set.mem_range_self i)
  refine ⟨I, hI, b, f, j, fun i => (heq i).symm, ?_, hf, ?_, ?_⟩
  · intro i hi
    apply b.ne_zero i
    rw [← heq i, hi, dlog_zero]
  · exact (hf j).resolve_left fun h => hj ⟨f j, h, heq j⟩
  · exact fun x hx => hzero _ ⟨x, hx, rfl⟩

end Q472Jac
