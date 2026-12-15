import Mathlib

open AlgebraicGeometry CategoryTheory Topology
namespace Positive

private theorem constructible_at_generic {Y : Scheme.{0}} [IrreducibleSpace Y]
    {S : Set Y} (h : IsConstructible S) :
    ∃ U : Y.Opens, genericPoint Y ∈ U ∧ ∀ y ∈ U, (y ∈ S ↔ genericPoint Y ∈ S) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact V ho _ =>
    by_cases hη : genericPoint Y ∈ V
    · exact ⟨⟨V,ho⟩,hη,fun _ hy => iff_of_true hy hη⟩
    · refine ⟨⊤,trivial,fun y _ => iff_of_false ?_ hη⟩
      exact fun hy => hη (((genericPoint_spec Y).mem_open_set_iff ho).mpr ⟨y,trivial,hy⟩)
  | union S _ T _ hs ht =>
    obtain ⟨U,hu,hs⟩ := hs
    obtain ⟨V,hv,ht⟩ := ht
    refine ⟨U ⊓ V,⟨hu,hv⟩,fun y hy => ?_⟩
    exact or_congr (hs y hy.1) (ht y hy.2)
  | compl S _ hs =>
    obtain ⟨U,hu,hs⟩ := hs
    exact ⟨U,hu,fun y hy => not_congr (hs y hy)⟩

theorem dominant_range {X Y : Scheme.{0}} [IrreducibleSpace Y] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (g : X ⟶ Y) [IsDominant g]
    [LocallyOfFinitePresentation g] [QuasiCompact g] :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ (U : Set Y) ⊆ Set.range g := by
  have h : IsConstructible (Set.range g) := by
    simpa only [Set.image_univ] using g.isConstructible_image .univ
  obtain ⟨U,hη,hu⟩ := constructible_at_generic h
  have hn : (U : Set Y).Nonempty := ⟨_,hη⟩
  obtain ⟨y,hy,hg⟩ := dense_iff_inter_open.mp g.denseRange _ U.isOpen hn
  exact ⟨U,hn,fun z hz => (hu z hz).mpr ((hu y hy).mp hg)⟩

#print axioms dominant_range
end Positive
