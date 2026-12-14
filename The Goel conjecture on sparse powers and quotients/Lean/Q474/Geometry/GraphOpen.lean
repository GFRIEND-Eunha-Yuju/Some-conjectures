import Q474.Geometry.Boundary
import Q474.Geometry.Compactification
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Monomial

/-!
The open used for the graph resolution contains the generic point of every
labelled hypersurface. Its complement inside the torus is of codimension
at least two. The larger boundary on the graph includes the inverse image
of that deleted locus.
-/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {k : Type} [Field k] {T X : Scheme.{0}} {ι κ : Type}

/-- Any union of whole labelled components of the new boundary is SNC. -/
theorem graphBoundary_subfamily {u : T ⟶ Sp k} (M : Resolution.Model u)
    (E : Set M.Y)
    (h : ∀ y ∈ E, ∃ i, y ∈ (M.V i).support ∧ ((M.V i).support : Set M.Y) ⊆ E) :
    SNC M.π E := by
  let s := {i : Fin M.n | ((M.V i).support : Set M.Y) ⊆ E}
  refine ⟨↥s, M.V ∘ Subtype.val, M.snc.restrict Subtype.val_injective, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨i, hi, hs⟩ := h y hy
    exact ⟨⟨i, hs⟩, hi⟩
  · rintro ⟨i, hi⟩
    exact i.property hi

/-- The common graph over the complement of collisions and singularities.
The projection is an isomorphism at all generic points of the divisors, and
every point outside its isomorphism locus inside T has codimension at least two. -/
theorem resolveIsolatedOpen [CharZero k] [IsIntegral T]
    (π : X ⟶ Sp k) [IsProjective π] (e : T ⟶ X) [IsOpenImmersion e] [IsDominant e]
    [Smooth (e ≫ π)] [Finite ι] {Z : ι → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l))
    (hp : ∀ i, Set.range (j i) ≠ Set.univ)
    [Finite κ] (σ : κ → Type) [∀ i, Finite (σ i)] (φ : ∀ i, T ⟶ PSpace (σ i)) :
    let U := isolatedOpen (e ≫ π) (fun i => (j i).ker)
    let g := U.ι ≫ e
    ∃ (M : Resolution.Model (g ≫ π)) (p : M.Y ⟶ X),
      M.Resolves g π p ∧ M.Extends (fun i => (j i).ker.comap U.ι) ∧
      Resolves π (Set.range g)ᶜ p ∧ Set.range g ⊆ isoLocus p ∧
      SNC M.π (Set.range M.j)ᶜ ∧
      (∀ i, e (j i (genericPoint (Z i))) ∈ isoLocus p) ∧
      (∀ x : T, x ∉ U → ∃ y : T, e y ∈ isoLocus p ∧
        genericPoint T ⤳ y ∧ genericPoint T ≠ y ∧ y ⤳ x ∧ y ≠ x) ∧
      ∃ Φ : ∀ i, M.Y ⟶ PSpace (σ i), ∀ i, M.j ≫ Φ i = U.ι ≫ φ i := by
  intro U g
  have hproper (i : ι) : (j i).ker.support ≠ ⊤ := by
    intro h
    apply hp i
    have he := (j i).support_ker.trans (j i).isClosedEmbedding.isClosed_range.closure_eq
    exact Set.eq_univ_of_forall fun x => he.le (show x ∈ (j i).ker.support by rw [h]; trivial)
  have hdom : IsDominant U.ι := isolatedOpen_dominant (f := e ≫ π) _ hproper
  have hn : Nonempty U := by
    obtain ⟨x, hx⟩ := (isolatedOpen_dense (f := e ≫ π) _ hproper).nonempty
    exact ⟨⟨x, hx⟩⟩
  have hint : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have hs : (g ≫ π).SNC (fun i => (j i).ker.comap U.ι) := by
    unfold g
    rw [Category.assoc]
    exact isolatedOpen_snc _ _
  obtain ⟨M, p, hr, he, hv, hi, hφ⟩ :=
    resolveWithProjections π g _ hs σ (fun i => U.ι ≫ φ i)
  have hiso (x : T) (hx : x ∈ U) : e x ∈ isoLocus p :=
    hi ⟨⟨x, hx⟩, rfl⟩
  refine ⟨M, p, hr, he, hv, hi, ?_, fun i => hiso _ (generic_mem_isolatedOpen j hc hd i),
    ?_, hφ⟩
  · refine graphBoundary_subfamily M _ ?_
    intro y hy
    obtain ⟨i, hi⟩ := not_forall.mp (mt (M.range y).mpr hy)
    exact ⟨i, not_not.mp hi, fun x hx h => (M.range x).mp h i hx⟩
  · intro x hx
    obtain ⟨y, hy, hchain⟩ := deletedPoint_chain (π := e ≫ π) j hc hd hp hx
    exact ⟨y, hiso y hy, hchain⟩

open Filter Topology
open OAI.NumberTheory.Transcendence Prelog LogSch
open AlgebraicGeometry.Scheme.IdealSheafData

private theorem nonunit_factor {R : Type} [CommRing R] [Fintype ι]
    {a : R} {z : ι → R} {n : ι → ℕ} (h : Associated a (∏ i, z i ^ n i))
    (ha : ¬ IsUnit a) : ∃ i, ¬ IsUnit (z i) ∧ z i ∣ a := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsUnit (z i ^ n i) := by
    by_contra! hu
    apply ha
    apply h.isUnit_iff.mpr
    suffices ∀ s : Finset ι, IsUnit (∏ i ∈ s, z i ^ n i) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (isUnit_one : IsUnit (1 : R))
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact (hu j).mul ih
  have hn : n i ≠ 0 := by
    intro e
    exact hi (by rw [e, pow_zero]; exact isUnit_one)
  refine ⟨i, fun h => hi (h.pow _), ?_⟩
  exact (dvd_pow_self _ hn).trans
    ((Finset.dvd_prod_of_mem (fun l => z l ^ n l) (Finset.mem_univ i)).trans h.symm.dvd)

variable {u : T ⟶ Sp k}

/-- A local equation invertible off the boundary is a monomial up to a unit. -/
theorem graphBoundary_monomial (M : Resolution.Model u) {x : M.Y}
    {z : Fin M.n → M.Y.Os x} (hz : ∀ i, (M.V i).stalk x = Ideal.span {z i})
    {s : M.Y.Raw} (hs : M.Y.RegAt x s)
    (hu : ∀ᶠ y in 𝓝 x, y ∈ Set.range M.j → IsUnit (s y)) :
    ∃ n : Fin M.n → ℕ, Associated (s x) (∏ i, z i ^ n i) := by
  let D := (Set.range M.j)ᶜ
  have hD (y : M.Y) : y ∈ D ↔ ∃ i, y ∈ (M.V i).support := by
    simp [D, M.range]
  have hunit : ∀ᶠ y in 𝓝 x, y ∉ D → IsUnit (s y) := by
    simpa only [D, Set.notMem_compl_iff] using hu
  exact (freeGenerators_labels M.snc hD hz).monomial ((divisorial M.Y Dᶜ).isLog x)
    ⟨s x, (mem_divisorialSub M.Y Dᶜ hs).mpr hunit⟩

/-- Local divisibility spreads to a neighbourhood, which is dense on the
irreducible boundary component that meets it. -/
theorem graphBoundary_component (M : Resolution.Model u) (I : M.Y.IdealSheafData)
    (hf : I.FG) (hp : ∀ y, ∃ a, I.stalk y = Ideal.span {a})
    (hb : (I.support : Set M.Y) ⊆ (Set.range M.j)ᶜ) (x : M.Y) (hx : x ∈ I.support) :
    ∃ i, x ∈ (M.V i).support ∧ ((M.V i).support : Set M.Y) ⊆ I.support := by
  obtain ⟨a, ha⟩ := hp x
  obtain ⟨s, hs, rfl⟩ := M.Y.exists_regAt a
  have hu : ∀ᶠ y in 𝓝 x, y ∈ Set.range M.j → IsUnit (s y) := by
    filter_upwards [(hf.fgAt x).eventually_eq (fgAt_span_singleton hs) ha] with y hy
    intro h
    have htop : I.stalk y = ⊤ := not_ne_iff.mp
      ((mem_support_iff_stalk_ne_top I).not.mp (fun h' => hb h' h))
    rwa [hy, Ideal.span_singleton_eq_top] at htop
  have hnu : ¬ IsUnit (s x) := by
    have := (mem_support_iff_stalk_ne_top I).mp hx
    rwa [ha, Ne, Ideal.span_singleton_eq_top] at this
  choose z hz using fun i => (M.snc.isCartier i).exists_stalk x
  obtain ⟨n, hn⟩ := graphBoundary_monomial M (fun i => (hz i).2) hs hu
  obtain ⟨i, hi, hd⟩ := nonunit_factor hn hnu
  have hxi : x ∈ (M.V i).support := by
    rw [mem_support_iff_stalk_ne_top, (hz i).2, Ne, Ideal.span_singleton_eq_top]
    exact hi
  have hle : I.stalk x ≤ (M.V i).stalk x := by
    rw [ha, (hz i).2, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact hd
  obtain ⟨W, hw, ho, hmem⟩ := mem_nhds_iff.mp (hf.eventually_stalk_le hle)
  refine ⟨i, hxi, ?_⟩
  intro y hy
  by_contra h
  obtain ⟨b, hb', hbw, hbi⟩ := (M.irreducible i).2 W (I.support : Set M.Y)ᶜ ho
    I.support.isClosed.isOpen_compl ⟨x, hxi, hmem⟩ ⟨y, hy, h⟩
  apply hbi
  apply (mem_support_iff_stalk_ne_top I).mpr
  intro ht
  have hle' : I.stalk b ≤ (M.V i).stalk b := hw hbw
  rw [ht] at hle'
  exact (mem_support_iff_stalk_ne_top (M.V i)).mp hb' (top_le_iff.mp hle')

/-- When the complement of the original torus is the support of a Cartier
divisor, its entire inverse image is SNC, even though the graph is only
required to preserve the smaller isolated open. -/
theorem graphTorusBoundary_components {W : Scheme.{0}} {π : X ⟶ Sp k}
    {i : T ⟶ W} {e : W ⟶ X}
    {M : Resolution.Model u} {p : M.Y ⟶ X} (hr : M.Resolves (i ≫ e) π p)
    {B : X.IdealSheafData} (hc : B.IsCartier)
    (he : (B.support : Set X) = (Set.range e)ᶜ) :
    ∀ y ∈ p ⁻¹' (Set.range e)ᶜ, ∃ l, y ∈ (M.V l).support ∧
      ((M.V l).support : Set M.Y) ⊆ p ⁻¹' (Set.range e)ᶜ := by
  have hs : ((B.comap p).support : Set M.Y) = p ⁻¹' (Set.range e)ᶜ := by
    rw [support_comap, ← he]
    rfl
  rw [← hs]
  apply graphBoundary_component M (B.comap p) (hc.fg.comap p)
  · intro y
    obtain ⟨a, _, ha⟩ := hc.exists_stalk (p y)
    refine ⟨p.mapOs y a, ?_⟩
    rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton]
  · rw [hs, ← hr.preimage]
    intro y hy h
    obtain ⟨t, ht⟩ := h
    exact hy ⟨i t, ht⟩

theorem graphTorusBoundary {W : Scheme.{0}} {π : X ⟶ Sp k} {i : T ⟶ W} {e : W ⟶ X}
    {M : Resolution.Model u} {p : M.Y ⟶ X} (hr : M.Resolves (i ≫ e) π p)
    {B : X.IdealSheafData} (hc : B.IsCartier)
    (he : (B.support : Set X) = (Set.range e)ᶜ) :
    SNC M.π (p ⁻¹' (Set.range e)ᶜ) :=
  graphBoundary_subfamily M _ (graphTorusBoundary_components hr hc he)

/-- The original torus boundary can be used either alone or with the
horizontal labelled divisors on exactly the same smooth graph. -/
theorem graphTorusBoundary_withLabels {W : Scheme.{0}} {π : X ⟶ Sp k}
    {i : T ⟶ W} {e : W ⟶ X} {M : Resolution.Model u} {p : M.Y ⟶ X}
    (hr : M.Resolves (i ≫ e) π p) {B : X.IdealSheafData} (hc : B.IsCartier)
    (he : (B.support : Set X) = (Set.range e)ᶜ)
    {D : ι → T.IdealSheafData} (hD : M.Extends D) :
    ∃ H : ι → M.Y.IdealSheafData, (∀ l, (H l).comap M.j = D l) ∧
      M.π.SNC (Sum.elim H M.V) ∧
      SNC M.π ((p ⁻¹' (Set.range e)ᶜ) ∪ {y | ∃ l, y ∈ (H l).support}) := by
  obtain ⟨H, hH, hs⟩ := hD
  let s := {l : Fin M.n | ((M.V l).support : Set M.Y) ⊆ p ⁻¹' (Set.range e)ᶜ}
  let a : ι ⊕ ↥s → ι ⊕ Fin M.n := Sum.map id Subtype.val
  have ha : Function.Injective a := by
    rintro (l | l) (r | r) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  refine ⟨H, hH, hs, _, _, hs.restrict ha, fun y => ⟨?_, ?_⟩⟩
  · rintro (hy | ⟨l, hl⟩)
    · obtain ⟨l, hl, hsub⟩ := graphTorusBoundary_components hr hc he y hy
      exact ⟨Sum.inr ⟨l, hsub⟩, hl⟩
    · exact ⟨Sum.inl l, hl⟩
  · rintro ⟨l | l, hl⟩
    · exact Or.inr ⟨l, hl⟩
    · exact Or.inl (l.property hl)

end Q474.Geometry
