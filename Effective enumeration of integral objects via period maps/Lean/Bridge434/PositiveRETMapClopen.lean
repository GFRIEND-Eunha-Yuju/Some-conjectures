import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Point.Section

open AlgebraicGeometry CategoryTheory Topology

namespace Positive

theorem ret_clopen {P T : SchFT ℂ} (p : P ⟶ T) [Etale p.hom] [IsSeparated p.hom]
    (s : T.ratPt → P.ratPt) (hs : Continuous s) (he : ∀ t, p.pt (s t) = t) :
    ∃ U : P.X.Opens, ∀ x : P.ratPt, x.val.support ∈ U ↔ x ∈ Set.range s := by
  have hl : IsLocalHomeomorph (p.pt : P.ratPt → T.ratPt) :=
    p.hom.isLocalHomeomorph_an p.over
  have hd : IsSeparatedMap (p.pt : P.ratPt → T.ratPt) :=
    p.hom.isSeparatedMap_an p.over
  have ho : IsOpen (Set.range s) := by
    have hi : (p.pt : P.ratPt → T.ratPt) ∘ s = id := funext he
    exact (hl.isOpenEmbedding_of_comp (by rw [hi]; exact IsOpenEmbedding.id) hs).isOpen_range
  have hc : IsClosed (Set.range s) := by
    have hr : Set.range s = {x : P.ratPt | s (p.pt x) = x} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact congrArg s (he t)
      · exact fun h => ⟨p.pt x, h⟩
    rw [hr]
    exact hd.isClosed_eqLocus (hs.comp hl.continuous) continuous_id
      (funext fun x => he (p.pt x))
  obtain ⟨V, hV, hv⟩ := P.π.clopen_of_an (Sp.pt (RingHom.id ℂ))
    (U := Set.range s) ⟨hc, ho⟩
  refine ⟨⟨V, hV.isOpen⟩, fun x => ?_⟩
  exact Set.ext_iff.mp hv x

end Positive
