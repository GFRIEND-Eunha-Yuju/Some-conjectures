import WholeSpecializePatch
import WholeOpenImage
import WholeSpreadRange

/-! # Images of specialized windows

The open image of `X` in `V` and a separately chosen cartesian model of `X`
need not have definitionally equal fibres. Compare their maps by their ranges
on scheme points. This does not assert that dominance survives arbitrary
base change, nor that a point lifts with its residue field unchanged.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry (range_fst_of_isPullback)

namespace Positive.Whole
noncomputable section

variable {B B' V V' X X' Y Y' : Scheme.{0}} {t : B' ⟶ B}
  {v : V' ⟶ V} {τ : V ⟶ B} {τ' : V' ⟶ B'} {y : Y' ⟶ Y} {ρ : Y ⟶ B} {ρ' : Y' ⟶ B'}
  {j : X ⟶ V} [IsOpenImmersion j] {g : X ⟶ Y} {x : X' ⟶ X} {g' : X' ⟶ Y'}

/-- The equation needed by `specializeOpenMap` follows from the equation on `X`. -/
theorem AtlasAction.openImageMap_top_over (eg : g ≫ ρ = j ≫ τ) :
    AtlasAction.openImageMap j ⊤ ((⊤ : X.Opens).ι ≫ g) ≫ ρ = (j ''ᵁ ⊤).ι ≫ τ := by
  apply AtlasAction.openImageMap_over (π := j ≫ τ) rfl
  rw [Category.assoc, eg]

section Compare
variable (sv : IsPullback v τ' τ t) (sy : IsPullback y ρ' ρ t)

/-- The actual inverse-image open, not a choice of a model for it. -/
theorem range_specializeOpenMap {U : V.Opens} (f : U.toScheme ⟶ Y) (ef : f ≫ ρ = U.ι ≫ τ) :
    Set.range (specializeOpenMap sv sy f ef) = y ⁻¹' Set.range f :=
  range_fst_of_isPullback (isPullback_specializeOpenMap sv sy f ef).flip

variable (eg : g ≫ ρ = j ≫ τ)

/-- Transport to the open image does not change the range before pulling back. -/
theorem range_specializeOpenMap_image_top :
    Set.range (specializeOpenMap sv sy _ (AtlasAction.openImageMap_top_over eg)) =
      y ⁻¹' Set.range g := by
  rw [range_specializeOpenMap, AtlasAction.openImageMap, OpenSpread.range_isoImage_top_inv_comp]

variable (sg : IsPullback x g' g y)
include sg

/-- No chosen identification between `X'` and the open in `V'` is needed. -/
theorem range_specializeOpenMap_eq :
    Set.range (specializeOpenMap sv sy _ (AtlasAction.openImageMap_top_over eg)) =
      Set.range g' :=
  (range_specializeOpenMap_image_top sv sy eg).trans (range_fst_of_isPullback sg.flip).symm

theorem isDominant_specializeOpenMap_iff :
    IsDominant (specializeOpenMap sv sy _ (AtlasAction.openImageMap_top_over eg)) ↔
      IsDominant g' := by
  simp only [isDominant_iff, DenseRange, range_specializeOpenMap_eq sv sy eg sg]

include sv sy eg in
/-- This also covers empty fibres, without assuming the target is nonempty. -/
theorem specialize_image_nonempty_iff :
    (v ⁻¹ᵁ (j ''ᵁ ⊤) : Set V').Nonempty ↔ Nonempty X' := by
  rw [← Scheme.Opens.nonempty_iff,
    ← Set.range_nonempty_iff_nonempty (f := specializeOpenMap sv sy _
      (AtlasAction.openImageMap_top_over eg)), range_specializeOpenMap_eq sv sy eg sg,
    Set.range_nonempty_iff_nonempty]

/-- A dominant map on a separately constructed nonempty target fibre suffices. -/
theorem specialize_image_of_dominant [Nonempty Y'] [IsDominant g'] :
    (v ⁻¹ᵁ (j ''ᵁ ⊤) : Set V').Nonempty ∧
      IsDominant (specializeOpenMap sv sy _ (AtlasAction.openImageMap_top_over eg)) :=
  ⟨(specialize_image_nonempty_iff sv sy eg sg).mpr g'.denseRange.nonempty,
    (isDominant_specializeOpenMap_iff sv sy eg sg).mpr inferInstance⟩

/-- For the chosen lifted action, keep saturation, nonemptiness, dominance and
invariance on one and the same window. Only the last property needs invariance. -/
theorem AtlasAction.Equivariant.specialize_image {S : Scheme.{0}} {D : Atlas S}
    {a : V ⟶ D.U} {a' : V' ⟶ D.U} {E : AtlasAction D a τ} {E' : AtlasAction D a' τ'}
    (hv : (E'.compBase t).Equivariant E v) (hs : E.Saturated (j ''ᵁ ⊤))
    (hi : E.Invariant (j ''ᵁ ⊤) (AtlasAction.openImageMap j ⊤ ((⊤ : X.Opens).ι ≫ g)))
    [Nonempty Y'] [IsDominant g'] :
    E'.Saturated (v ⁻¹ᵁ (j ''ᵁ ⊤)) ∧ (v ⁻¹ᵁ (j ''ᵁ ⊤) : Set V').Nonempty ∧
      IsDominant (specializeOpenMap sv sy _ (AtlasAction.openImageMap_top_over eg)) ∧
      E'.Invariant (v ⁻¹ᵁ (j ''ᵁ ⊤))
        (specializeOpenMap sv sy _ (AtlasAction.openImageMap_top_over eg)) := by
  obtain ⟨hne, hd⟩ := specialize_image_of_dominant sv sy eg sg
  exact ⟨hv.saturated_preimage hs, hne, hd,
    hv.invariant_baseChange sy hi (specializeOpenMap_fst ..) (specializeOpenMap_snd ..)⟩

end Compare

/-- On the residue-field fibre at `s`, it suffices that an open contained in
`range g` meets the preirreducible target fibre. No fibre dominance is assumed. -/
theorem specialize_image_fiber_of_open (eg : g ≫ ρ = j ≫ τ) (s : B)
    [PreirreducibleSpace (ρ.fiber s)] (W : Y.Opens) (hW : (W : Set Y) ⊆ Set.range g)
    (hs : s ∈ ρ '' (W : Set Y)) :
    (τ.fiberι s ⁻¹ᵁ (j ''ᵁ ⊤) : Set (τ.fiber s)).Nonempty ∧
      IsDominant (specializeOpenMap (IsPullback.of_hasPullback τ (B.fromSpecResidueField s))
        (IsPullback.of_hasPullback ρ (B.fromSpecResidueField s)) _
        (AtlasAction.openImageMap_top_over eg)) := by
  obtain ⟨p, hp, he⟩ := hs
  obtain ⟨q, hq⟩ : p ∈ Set.range (ρ.fiberι s) := by rw [ρ.range_fiberι]; exact he
  have : Nonempty (ρ.fiber s) := ⟨q⟩
  have hd : IsDominant (pullback.snd g (ρ.fiberι s)) := by
    rw [isDominant_iff, DenseRange, Scheme.Pullback.range_snd]
    have ho := W.isOpen.preimage (ρ.fiberι s).continuous
    exact (ho.dense ⟨q, by rw [Set.mem_preimage, hq]; exact hp⟩).mono (Set.preimage_mono hW)
  exact specialize_image_of_dominant (Y' := ρ.fiber s)
    (IsPullback.of_hasPullback τ (B.fromSpecResidueField s))
    (IsPullback.of_hasPullback ρ (B.fromSpecResidueField s)) eg
    (IsPullback.of_hasPullback g (ρ.fiberι s))

#print axioms range_specializeOpenMap_eq
#print axioms isDominant_specializeOpenMap_iff
#print axioms specialize_image_nonempty_iff
#print axioms specialize_image_of_dominant
#print axioms AtlasAction.Equivariant.specialize_image
#print axioms specialize_image_fiber_of_open

end
end Positive.Whole
