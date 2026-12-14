import Q473.CountBridge.BaseChange

/-!
# Transport of rational points along a dominant map on an open subscheme
-/

open CategoryTheory AlgebraicGeometry

namespace Q473.CountBridge

universe u

variable {X Y U S : Scheme.{u}}

/-- Restriction to an open subscheme preserves density of rational points.
Since the base has one point, a section meeting the open factors through it. -/
theorem dense_sectionPoints_open [Subsingleton S]
    (f : X ⟶ S) (i : U ⟶ X) [IsOpenImmersion i]
    (hd : Dense (sectionPoints f)) : Dense (sectionPoints (i ≫ f)) := by
  refine dense_iff_inter_open.mpr fun V hV hne => ?_
  obtain ⟨_, ⟨z, hz, rfl⟩, s, hs, t, ht⟩ :=
    dense_iff_inter_open.mp hd (i '' V)
      (i.isOpenEmbedding.isOpenMap V hV) (hne.image i)
  have hr : Set.range s ⊆ Set.range i := by
    rintro _ ⟨w, rfl⟩
    exact ⟨z, ht.symm.trans (congrArg s (Subsingleton.elim t w))⟩
  refine ⟨z, hz, IsOpenImmersion.lift i s hr, ?_, t, ?_⟩
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, hs]
  · apply i.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, ht]

/-- A dominant morphism over the base takes a dense set of rational points
to a dense subset of rational points on the target. -/
theorem dense_sectionPoints_dominant (f : X ⟶ S) (g : Y ⟶ S)
    (p : X ⟶ Y) [IsDominant p] (hp : p ≫ g = f)
    (hd : Dense (sectionPoints f)) : Dense (sectionPoints g) := by
  refine dense_iff_inter_open.mpr fun V hV hne => ?_
  have hr : Dense (Set.range p) := p.denseRange
  obtain ⟨_, hy, x, rfl⟩ := dense_iff_inter_open.mp hr V hV hne
  obtain ⟨z, hz, s, hs, t, ht⟩ :=
    dense_iff_inter_open.mp hd (p ⁻¹' V) (hV.preimage p.continuous) ⟨x, hy⟩
  refine ⟨p z, hz, s ≫ p, ?_, t, ?_⟩
  · rw [Category.assoc, hp, hs]
  · rw [Scheme.Hom.comp_apply, ht]

/-- A dominant map defined on an open subscheme carries density of
rational points of the ambient scheme to density on the target. -/
theorem dense_sectionPoints_dominant_open [Subsingleton S]
    (f : X ⟶ S) (g : Y ⟶ S)
    (i : U ⟶ X) [IsOpenImmersion i]
    (p : U ⟶ Y) [IsDominant p] (hp : p ≫ g = i ≫ f)
    (hd : Dense (sectionPoints f)) : Dense (sectionPoints g) :=
  dense_sectionPoints_dominant _ g p hp (dense_sectionPoints_open f i hd)

theorem not_dense_of_dominant_open [Subsingleton S]
    (f : X ⟶ S) (g : Y ⟶ S)
    (i : U ⟶ X) [IsOpenImmersion i]
    (p : U ⟶ Y) [IsDominant p] (hp : p ≫ g = i ≫ f)
    (h : ¬ Dense (sectionPoints g)) : ¬ Dense (sectionPoints f) :=
  fun hd => h (dense_sectionPoints_dominant_open f g i p hp hd)

end Q473.CountBridge
