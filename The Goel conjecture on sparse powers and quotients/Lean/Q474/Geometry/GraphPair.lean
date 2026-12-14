import Q474.Geometry.GraphOpen

/-!
The two boundaries for the truncated counts. The larger one includes all
exceptional divisors over the singular and collision loci. Its support is
exactly the inverse image of the exterior together with the zero loci.
-/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {k : Type} [Field k] {T X : Scheme.{0}} {ι κ : Type}

/-- This equality needs only that the deleted locus in T lies in the union
of the given hypersurfaces. All intersections and singular points may be
deleted, including the entire intersection of any two distinct labels. -/
theorem graphPairSupport {π : X ⟶ Sp k} {e : T ⟶ X} [IsOpenImmersion e]
    {Z : ι → Scheme.{0}} (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    {U : T.Opens} (hu : ∀ x, (∀ i, x ∉ (j i).ker.support) → x ∈ U)
    {u : U.toScheme ⟶ Sp k} {M : Resolution.Model u} {p : M.Y ⟶ X}
    (hr : M.Resolves (U.ι ≫ e) π p) :
    ((Set.range M.j)ᶜ ∪ M.j '' {x | ∃ i, x ∈ ((j i).ker.comap U.ι).support}) =
      p ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (j i)) := by
  have supp (i : ι) : ((j i).ker.support : Set T) = Set.range (j i) :=
    (j i).support_ker.trans (j i).isClosedEmbedding.isClosed_range.closure_eq
  have mem (x : U.toScheme) (i : ι) :
      x ∈ ((j i).ker.comap U.ι).support ↔ U.ι x ∈ Set.range (j i) := by
    rw [Scheme.IdealSheafData.support_comap, ← supp]
    rfl
  have comm (x : U.toScheme) : p (M.j x) = e (U.ι x) := by
    rw [← Scheme.Hom.comp_apply, hr.comm]
    rfl
  ext y
  constructor
  · rintro (hy | ⟨x, ⟨i, hi⟩, rfl⟩)
    · by_cases ht : p y ∈ Set.range e
      · obtain ⟨x, hx⟩ := ht
        apply Or.inr
        by_contra h
        have hxU : x ∈ U := hu x fun i hi =>
          h (Set.mem_iUnion.mpr ⟨i, x, (supp i).le hi, hx⟩)
        exact hy (hr.preimage.le ⟨⟨x, hxU⟩, hx⟩)
      · exact Or.inl ht
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, U.ι x, (mem x i).mp hi, (comm x).symm⟩)
  · intro h
    by_cases hy : y ∈ Set.range M.j
    · obtain ⟨x, rfl⟩ := hy
      change p (M.j x) ∈ (Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (j i) at h
      rw [comm] at h
      rcases h with h | h
      · exact (h (Set.mem_range_self _)).elim
      · obtain ⟨i, v, hv, he⟩ := Set.mem_iUnion.mp h
        have eq := e.isEmbedding.injective he
        exact Or.inr ⟨x, ⟨i, (mem x i).mpr (eq ▸ hv)⟩, rfl⟩
    · exact Or.inl hy

/-- Fibrewise contact on the full torus. This also includes fibres above
points removed from the isolated open. -/
theorem graphPairContact {Y : Scheme.{0}} {e : T ⟶ X} [IsOpenImmersion e]
    {Z : ι → Scheme.{0}} (j : ∀ i, Z i ⟶ T) {p : Y ⟶ X} {D : Set Y}
    (hD : D = p ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (j i)))
    {y : Y} {t : T} (hy : p y = e t) :
    y ∉ p ⁻¹' (Set.range e)ᶜ ∧ (y ∈ D ↔ ∃ i, t ∈ Set.range (j i)) := by
  refine ⟨fun h => h ⟨t, hy.symm⟩, ?_⟩
  rw [hD, Set.mem_preimage, hy]
  constructor
  · rintro (h | h)
    · exact (h ⟨t, rfl⟩).elim
    · obtain ⟨i, x, hx, he⟩ := Set.mem_iUnion.mp h
      exact ⟨i, e.isEmbedding.injective he ▸ hx⟩
  · rintro ⟨i, hi⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, t, hi, rfl⟩)

theorem resolveGraphPair [CharZero k] [IsIntegral T]
    (π : X ⟶ Sp k) [IsProjective π] (e : T ⟶ X) [IsOpenImmersion e] [IsDominant e]
    [Smooth (e ≫ π)] {B : X.IdealSheafData} (hb : B.IsCartier)
    (he : (B.support : Set X) = (Set.range e)ᶜ)
    [Finite ι] {Z : ι → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l))
    (hp : ∀ i, Set.range (j i) ≠ Set.univ)
    [Finite κ] (σ : κ → Type) [∀ i, Finite (σ i)] (φ : ∀ i, T ⟶ PSpace (σ i)) :
    let U := isolatedOpen (e ≫ π) (fun i => (j i).ker)
    let g := U.ι ≫ e
    ∃ (M : Resolution.Model (g ≫ π)) (p : M.Y ⟶ X),
      let D := (Set.range M.j)ᶜ ∪ M.j '' {x | ∃ i, x ∈ ((j i).ker.comap U.ι).support}
      M.Resolves g π p ∧ M.Extends (fun i => (j i).ker.comap U.ι) ∧
      Resolves π (Set.range g)ᶜ p ∧ Set.range g ⊆ isoLocus p ∧
      (∀ i, e (j i (genericPoint (Z i))) ∈ isoLocus p) ∧
      (∀ x : T, x ∉ U → ∃ y : T, e y ∈ isoLocus p ∧
        genericPoint T ⤳ y ∧ genericPoint T ≠ y ∧ y ⤳ x ∧ y ≠ x) ∧
      SNC M.π (p ⁻¹' (Set.range e)ᶜ) ∧ SNC M.π D ∧
      (p ⁻¹' (Set.range e)ᶜ) ⊆ D ∧
      D = p ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (j i)) ∧
      ∃ Φ : ∀ i, M.Y ⟶ PSpace (σ i), ∀ i, M.j ≫ Φ i = U.ι ≫ φ i := by
  intro U g
  obtain ⟨M, p, hr, hD, hv, hi, _, hgen, hchain, hφ⟩ :=
    resolveIsolatedOpen π e j hc hd hp σ φ
  have eq := graphPairSupport (U := U) j (fun _ h => mem_isolatedOpen_of_inactive h) hr
  refine ⟨M, p, hr, hD, hv, hi, hgen, hchain, graphTorusBoundary hr hb he,
    sncWithOldBoundary M hD, ?_, eq, hφ⟩
  rw [eq]
  exact fun _ h => Or.inl h

end Q474.Geometry
