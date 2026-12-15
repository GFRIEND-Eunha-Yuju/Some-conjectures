import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Point.Section

open AlgebraicGeometry CategoryTheory

namespace Positive

theorem ret_surj {X Y : SchFT ℂ} (f : X ⟶ Y) [IsOpenImmersion f.hom]
    (h : Function.Surjective (fun x : X.ratPt => f.pt x)) : IsIso f.hom := by
  haveI : Surjective f.hom := by
    constructor
    intro y
    by_contra hy
    obtain ⟨z, hz⟩ := SFT.exists_ratPt_mem (X := Y)
      (Z := (Set.range f.hom)ᶜ) ⟨y, hy⟩
      f.hom.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
    exact hz ((f.ratPt_mem_range z).mp (h z))
  exact AlgebraicGeometry.Flat.isIso_of_surjective_of_mono f.hom

end Positive
