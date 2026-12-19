import WholeInfinite

/-! # Uniqueness of a reduced node in a fixed chart

A nonempty difference of the two closed supports would yield a `qbar`-point detected by
`OnNode`. Reducedness is needed only to lift the two support inclusions to morphisms.
-/

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace Positive.Whole

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) {Z Z' : Scheme.{0}}
  (i : Z ⟶ Sp (qbar ⊗[ℤ] U)) (i' : Z' ⟶ Sp (qbar ⊗[ℤ] U))
  [IsClosedImmersion i] [IsClosedImmersion i']

/-- Test containment on the affine chart, with no groupoid or saturation hypothesis. -/
private theorem range_subset_of_onNode
    (h : ∀ x : Sp qbar ⟶ D.U, OnNode T i x → OnNode T i' x) :
    Set.range i ⊆ Set.range i' := by
  have : LocallyOfFiniteType (i ≫ scalarProjection U) :=
    (chartSchFT T i).sft.toLocallyOfFiniteType
  by_contra hn
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Set.not_subset.mp hn
  obtain ⟨⟨z, hz⟩, hz'⟩ := (i ≫ scalarProjection U).exists_geom_of_locallyClosed
    (Sp.pt (RingHom.id qbar)) (show (i ⁻¹' (Set.range i')ᶜ).Nonempty from ⟨p, hp⟩)
    (i'.isClosedEmbedding.isClosed_range.isOpen_compl.preimage i.continuous).isLocallyClosed
  obtain ⟨a, _, ha⟩ := baseCoords_eval T.l i (i ≫ scalarProjection U) rfl z hz
  let x := Sp.map a ≫ T.u.inv
  have hx : coord T.u x = a := by
    apply ZeroJoin.ring_ext
    rw [coord_spec, show x = Sp.map a ≫ T.u.inv from rfl, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  have he : z.hom ≫ i = chartPoint T x := by
    change (i.pt z).hom = (Sp.pt (tensorEval (coord T.u x))).hom
    rw [hx, ← ha, Sp.pt_toRingHom]
  obtain ⟨v, hv⟩ := h x ⟨z.hom, he⟩
  apply hz'
  refine ⟨v default, ?_⟩
  rw [← support_default z]
  exact congrArg (fun f ↦ f default) (hv.trans he.symm)

/-- Equal `OnNode` tests determine the reduced closed subscheme over the chart. -/
theorem exists_iso_of_onNode_iff [AlgebraicGeometry.IsReduced Z] [AlgebraicGeometry.IsReduced Z']
    (h : ∀ x : Sp qbar ⟶ D.U, OnNode T i x ↔ OnNode T i' x) :
    ∃ e : Z ≅ Z', e.hom ≫ i' = i := by
  obtain ⟨f, hf⟩ := IsClosedImmersion.exists_lift_of_reduced i i'
    (range_subset_of_onNode T i i' fun x ↦ (h x).mp)
  obtain ⟨g, hg⟩ := IsClosedImmersion.exists_lift_of_reduced i' i
    (range_subset_of_onNode T i' i fun x ↦ (h x).mpr)
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc, hg, hf, Category.id_comp]
  · apply (cancel_mono i').mp
    rw [Category.assoc, hf, hg, Category.id_comp]

#print axioms exists_iso_of_onNode_iff

end Positive.Whole
