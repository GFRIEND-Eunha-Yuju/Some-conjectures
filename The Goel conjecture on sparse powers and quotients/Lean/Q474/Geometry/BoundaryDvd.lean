import Q474.Geometry.GraphPair
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced

/-! Divisibility of reduced boundary equations on the preserved graph open. -/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {X U S : Scheme.{0}} {f : X ⟶ S} {B D : Set X} {ι : Type}

theorem boundarySection_dvd [IsReduced S] (hB : SNC f B) (hD : SNC f D)
    (h : B ⊆ D) (x : X) : boundarySection B x ∣ boundarySection D x :=
  ((cuts_boundary hB.isCartier).dvd_iff (cuts_boundary hD.isCartier) x).mpr
    (stalk_mono (boundaryIdeal_antitone h) x)

/-- Equality of the reduced ideals on an open gives divisibility in the
ambient stalk, using the isomorphism on local rings. -/
theorem dvd_boundarySection_on_open [IsReduced S] (hD : SNC f D)
    (j : U ⟶ X) [IsOpenImmersion j] {t : X.Raw} {L : U.Line}
    (ht : Cuts (boundaryIdeal (j ⁻¹' D)) L (j.rawMap t)) {x : X}
    (hx : x ∈ Set.range j) : t x ∣ boundarySection D x := by
  obtain ⟨y, rfl⟩ := hx
  rw [boundaryIdeal_comap] at ht
  have hd := (ht.dvd_iff ((cuts_boundary hD.isCartier).comap j) y).mpr le_rfl
  rw [j.rawMap_apply, j.rawMap_apply] at hd
  obtain ⟨b, hb⟩ := hd
  obtain ⟨a, rfl⟩ := (j.bijective_mapOs y).surjective b
  exact ⟨a, (j.bijective_mapOs y).injective (by rw [map_mul, hb])⟩

theorem cuts_finset_product {I : ι → U.IdealSheafData} {L : ι → U.Line}
    {s : ι → U.Raw} (h : ∀ i, Cuts (I i) (L i) (s i)) (a : Finset ι) :
    Cuts (∏ i ∈ a, I i) (∏ i ∈ a, L i) (∏ i ∈ a, s i) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Cuts.top
  | @insert i a hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

variable {k : Type} [Field k] {u : U ⟶ Sp k}

theorem graph_open_boundaryIdeal [Fintype ι] (M : Resolution.Model u)
    {I : ι → U.IdealSheafData} (hI : M.Extends I) :
    boundaryIdeal (M.j ⁻¹' ((Set.range M.j)ᶜ ∪
      M.j '' {x | ∃ i, x ∈ (I i).support})) = ∏ i, I i := by
  obtain ⟨H, hH, hs⟩ := hI
  have hu : u.SNC I := by
    have h := (hs.restrict (e := Sum.inl) (fun _ _ he => Sum.inl.inj he)).precomp M.j
    change (M.j ≫ M.π).SNC (fun i => (H i).comap M.j) at h
    rwa [M.over, funext hH] at h
  apply boundaryIdeal_eq_prod hu
  intro x
  constructor
  · rintro (h | ⟨y, hy, he⟩)
    · exact (h (Set.mem_range_self x)).elim
    · exact M.j.isEmbedding.injective he ▸ hy
  · exact fun h => Or.inr ⟨x, h, rfl⟩

/-- Each restricted section cuts out its original label on the isolated open. -/
theorem graph_product_dvd_boundarySection [Fintype ι] (M : Resolution.Model u)
    {I : ι → U.IdealSheafData} (hI : M.Extends I)
    {L : ι → U.Line} {t : ι → M.Y.Raw}
    (ht : ∀ i, Cuts (I i) (L i) (M.j.rawMap (t i))) {x : M.Y} (hx : x ∈ Set.range M.j) :
    (∏ i, t i) x ∣ boundarySection
      ((Set.range M.j)ᶜ ∪ M.j '' {a | ∃ i, a ∈ (I i).support}) x := by
  refine dvd_boundarySection_on_open (sncWithOldBoundary M hI) M.j
    (L := ∏ i, L i) ?_ hx
  rw [graph_open_boundaryIdeal M hI, map_prod]
  exact cuts_finset_product ht Finset.univ

end Q474.Geometry
