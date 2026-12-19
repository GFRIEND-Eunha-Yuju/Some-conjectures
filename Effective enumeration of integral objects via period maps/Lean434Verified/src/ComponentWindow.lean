import CoarseModels
import CoarseOpen

/-! # A window on one clopen part of the normalization

The ambient comparison map is needed on the whole normalization, although
its values are used only on the selected part.  A retraction to that part
exists over ℂ. No map from the other components to the original atlas is changed.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive Positive.PathGeneration Positive.TransportAdapter
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {N X W O T Z : SchFT ℂ}

/-- A clopen immersion with a point on its source splits over the base.
The two restrictions of the splitting are given explicitly. -/
theorem component_retraction (e : X ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (x : X.ratPt) : ∃ d : N ⟶ X, e ≫ d = 𝟙 X ∧
      ∀ {Y : Scheme.{0}} (b : Y ⟶ N.X), Disjoint (Set.range b) (Set.range e.hom) →
        b ≫ d.hom = b ≫ N.π ≫ x.val.hom := by
  let V : N.X.Opens := ⟨(Set.range e.hom)ᶜ,e.hom.isClosedMap.isClosed_range.isOpen_compl⟩
  have h : IsCompl e.hom.opensRange V.ι.opensRange := by
    rw [V.opensRange_ι]
    convert! (show IsCompl (Set.range e.hom) (Set.range e.hom)ᶜ from isCompl_compl)
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj]
    rfl
  obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl e.hom V.ι h
  let f := BinaryCofan.mk (𝟙 X.X) (V.ι ≫ N.π ≫ x.val.hom)
  let r : N.X ⟶ X.X := hc.desc f
  have he : e.hom ≫ r = 𝟙 X.X := hc.fac f ⟨WalkingPair.left⟩
  have hv : V.ι ≫ r = V.ι ≫ N.π ≫ x.val.hom := hc.fac f ⟨WalkingPair.right⟩
  have hx : x.val.hom ≫ X.π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom x.property).trans Sp.map_id
  have hr : r ≫ X.π = N.π := by
    apply hc.hom_ext
    rintro ⟨i⟩
    cases i
    · change e.hom ≫ r ≫ X.π = e.hom ≫ N.π
      rw [← Category.assoc, he, Category.id_comp, e.over]
    · change V.ι ≫ r ≫ X.π = V.ι ≫ N.π
      rw [← Category.assoc, hv, Category.assoc, Category.assoc, hx, Category.comp_id]
  refine ⟨⟨r,hr⟩, SFT.Hom.ext he, ?_⟩
  intro Y b hb
  have hsub : Set.range b ⊆ Set.range V.ι := by
    rw [V.range_ι]
    exact Set.disjoint_left.mp hb
  let l := IsOpenImmersion.lift V.ι b hsub
  have hl : l ≫ V.ι = b := IsOpenImmersion.lift_fac ..
  change b ≫ r = _
  rw [← hl, Category.assoc, hv, Category.assoc]

#print axioms component_retraction
end Positive.Active
end
