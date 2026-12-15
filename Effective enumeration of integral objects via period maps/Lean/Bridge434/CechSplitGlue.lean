import EtaleSection
import Mathlib.AlgebraicGeometry.Gluing

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

variable {I : Type} {T X : Scheme.{0}} (p : X ⟶ T) [Etale p]
    (s : I → (T ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 T)
    (hc : ∀ x : X, ∃ i, ∃ t, s i t = x)

private def splitCover : Scheme.OpenCover.{0} X where
  I₀ := I
  X _ := T
  f := s
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hc, fun i => Q478.External.etale_section_open p (s i) (hs i)⟩

include hs hc

theorem split_ext {Y : Scheme.{0}} (u v : X ⟶ Y)
    (h : ∀ i, s i ≫ u = s i ≫ v) : u = v :=
  (splitCover p s hs hc).hom_ext u v h

theorem split_glue {Y : Scheme.{0}} (r : I → (T ⟶ Y))
    (hr : ∀ (i j : I) (W : Scheme.{0}) (u v : W ⟶ T),
      u ≫ s i = v ≫ s j → u ≫ r i = v ≫ r j) :
    ∃! z : X ⟶ Y, ∀ i, s i ≫ z = r i := by
  have h (i j : I) : pullback.fst (s i) (s j) ≫ r i =
      pullback.snd (s i) (s j) ≫ r j :=
    hr i j _ _ _ pullback.condition
  let U := splitCover p s hs hc
  refine ⟨U.glueMorphisms r h, fun i => U.ι_glueMorphisms r h i, ?_⟩
  intro z hz
  exact split_ext p s hs hc z _ (fun i => (hz i).trans (U.ι_glueMorphisms r h i).symm)

#print axioms split_glue
#print axioms split_ext
end
end Bridge434.Cech
