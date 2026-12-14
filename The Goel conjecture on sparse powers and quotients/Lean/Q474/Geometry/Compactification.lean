import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Vojta.Geometry.Birational.Resolution
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image

/-!
Simultaneous compactification of a dense open with prescribed projective maps.
The projections need only be defined on the open. The two boundary statements
use the closed-set convention of the effective Vojta development.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {k : Type} [Field k] {U X : Scheme.{0}} {ι κ : Type}

/-- Embed the entire graph in a scheme projective over the original ambient
scheme. The target projective spaces can have different dimensions. -/
theorem projectiveGraph (j : U ⟶ X) [IsImmersion j]
    (σ : ι → Type) [∀ i, Finite (σ i)] (φ : ∀ i, U ⟶ PSpace (σ i)) (s : Finset ι) :
    ∃ (B : Scheme.{0}) (g : U ⟶ B) (b : B ⟶ X),
      IsImmersion g ∧ IsProjective b ∧ g ≫ b = j ∧
        ∀ i ∈ s, ∃ q : B ⟶ PSpace (σ i), g ≫ q = φ i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨X, j, 𝟙 X, inferInstance, inferInstance, Category.comp_id _, ?_⟩
    simp
  | @insert i s _ ih =>
    obtain ⟨B, g, b, hg, hb, hj, hq⟩ := ih
    have hi : IsImmersion (prod.lift g (φ i)) :=
      @IsImmersion.of_comp _ _ _ (prod.lift g (φ i)) prod.fst
        (by rw [prod.lift_fst]; exact hg)
    refine ⟨B ⨯ PSpace (σ i), prod.lift g (φ i), prod.fst ≫ b, hi,
      inferInstance, ?_, ?_⟩
    · rw [← Category.assoc, prod.lift_fst, hj]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨prod.snd, prod.lift_snd ..⟩
      · obtain ⟨q, h⟩ := hq a ha
        exact ⟨prod.fst ≫ q, by rw [← Category.assoc, prod.lift_fst, h]⟩

/-- On one projective birational model all prescribed projective maps extend
and the original labelled SNC divisor extends across the new boundary.
The pullback square and the Vojta resolution both refer to the original X. -/
theorem resolveWithProjections [CharZero k] [IsIntegral U]
    (π : X ⟶ Sp k) [IsProjective π] (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (D : κ → U.IdealSheafData) (hD : (j ≫ π).SNC D)
    [Finite ι] (σ : ι → Type) [∀ i, Finite (σ i)] (φ : ∀ i, U ⟶ PSpace (σ i)) :
    ∃ (M : Resolution.Model (j ≫ π)) (p : M.Y ⟶ X),
      M.Resolves j π p ∧ M.Extends D ∧ Resolves π (Set.range j)ᶜ p ∧
      Set.range j ⊆ isoLocus p ∧
      ∃ Φ : ∀ i, M.Y ⟶ PSpace (σ i), ∀ i, M.j ≫ Φ i = φ i := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨B, g, b, hg, hb, hj, hq⟩ := projectiveGraph j σ φ Finset.univ
  have hgraph : g ≫ b ≫ π = j ≫ π := by rw [← Category.assoc, hj]
  have := IsProjective.isQuasiProjective (b ≫ π)
  obtain ⟨M, a, ha, he⟩ :
      ∃ (M : Resolution.Model (j ≫ π)) (a : M.Y ⟶ B),
        M.Resolves g (b ≫ π) a ∧ M.Extends D := by
    rw [← hgraph] at hD ⊢
    exact Resolution.resolveExt_proof hD
  let p := a ≫ b
  have hp : IsProjective p := IsProjective.comp a b (hf := ha.projective)
  have := IsProjective.isProper p
  have : IsDominant M.j := ⟨M.dense⟩
  have := Smooth.isReduced M.π
  have := irreducibleSpace_of_isDominant M.j
  have comm : M.j ≫ p = j := by
    unfold p
    rw [← Category.assoc, ha.comm, hj]
  have over : p ≫ π = M.π := (Category.assoc a b π).trans ha.over
  have pb := isPullback_of_dominant_section comm
  have preimage : p ⁻¹' Set.range j = Set.range M.j :=
    (range_fst_of_isPullback pb).symm
  refine ⟨M, p, ⟨hp, fun _ => by rw [← over]; infer_instance, over, comm, preimage, pb⟩,
    he, ⟨isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance,
      Birat.of_dominant_section comm, ?_⟩,
    range_subset_isoLocus_of_dominant_section comm, ?_⟩
  · rw [over]
    refine ⟨_, M.V, M.snc, fun y => ?_⟩
    rw [Set.preimage_compl, preimage, Set.mem_compl_iff, M.range]
    simp
  · choose q h using fun i => hq i (Finset.mem_univ i)
    exact ⟨fun i => a ≫ q i, fun i => by rw [← Category.assoc, ha.comm, h]⟩

/-- Adding the old divisor on the open to the whole new boundary gives SNC
as a closed set, even though the horizontal extensions were supplied as ideals. -/
theorem sncWithOldBoundary {u : U ⟶ Sp k} (M : Resolution.Model u)
    {D : κ → U.IdealSheafData} (he : M.Extends D) :
    SNC M.π ((Set.range M.j)ᶜ ∪ M.j '' {x : U | ∃ i, x ∈ (D i).support}) := by
  obtain ⟨H, hH, hs⟩ := he
  have mem (x : U) (i : κ) : x ∈ (D i).support ↔ M.j x ∈ (H i).support := by
    rw [← hH i, Scheme.IdealSheafData.support_comap]
    rfl
  refine ⟨_, Sum.elim H M.V, hs, fun y => ⟨?_, ?_⟩⟩
  · rintro (hy | ⟨x, ⟨i, hx⟩, rfl⟩)
    · rw [Set.mem_compl_iff, M.range] at hy
      obtain ⟨i, hi⟩ := not_forall.mp hy
      exact ⟨Sum.inr i, not_not.mp hi⟩
    · exact ⟨Sum.inl i, (mem x i).mp hx⟩
  · rintro ⟨i | i, hi⟩
    · by_cases h : y ∈ Set.range M.j
      · obtain ⟨x, rfl⟩ := h
        exact Or.inr ⟨x, ⟨i, (mem x i).mpr hi⟩, rfl⟩
      · exact Or.inl h
    · exact Or.inl fun hy => (M.range y).mp hy i hi

/-- A closed exception upstairs projects to a closed exception in X. On the
specified open its inverse image is exactly the original exception restricted
along M.j, hence is proper whenever the upstairs exception is proper. -/
theorem projectException {u : U ⟶ Sp k} {M : Resolution.Model u}
    {j : U ⟶ X} [IsImmersion j] {π : X ⟶ Sp k} {p : M.Y ⟶ X}
    (hr : M.Resolves j π p) {E : Set M.Y} (hc : IsClosed E) (hne : E ≠ Set.univ) :
    IsClosed (p '' E) ∧ j ⁻¹' (p '' E) = M.j ⁻¹' E ∧
      j ⁻¹' (p '' E) ≠ Set.univ ∧ p '' E ≠ Set.univ := by
  have : IsProjective p := hr.projective
  have := IsProjective.isProper p
  have eq : j ⁻¹' (p '' E) = M.j ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have h : y ∈ p ⁻¹' Set.range j := ⟨x, he.symm⟩
      rw [hr.preimage] at h
      obtain ⟨z, rfl⟩ := h
      rw [← Scheme.Hom.comp_apply, hr.comm] at he
      obtain rfl := j.isEmbedding.injective he
      exact hy
    · intro hx
      exact ⟨M.j x, hx, by rw [← Scheme.Hom.comp_apply, hr.comm]⟩
  have proper : j ⁻¹' (p '' E) ≠ Set.univ := by
    rw [eq]
    obtain ⟨x, hx⟩ := M.dense.exists_mem_open hc.isOpen_compl (Set.nonempty_compl.mpr hne)
    intro h
    exact hx (show x ∈ M.j ⁻¹' E by rw [h]; trivial)
  exact ⟨p.isClosedMap _ hc, eq, proper, fun h => proper (by rw [h, Set.preimage_univ])⟩

end Q474.Geometry
