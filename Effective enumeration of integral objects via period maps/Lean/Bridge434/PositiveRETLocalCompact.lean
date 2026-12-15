import PositiveRETNormalGeneral
import OAI.NumberTheory.Transcendence.Geo.An.Proper
open AlgebraicGeometry CategoryTheory Limits Topology
namespace Positive
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
theorem ret_ratPt_compact_local (X : SchFT ℂ) [h : IsQuasiProjective X.π] :
    LocallyCompactSpace X.ratPt := by
  obtain ⟨ι,hi,a,ha⟩ := h.embedding
  obtain ⟨Z,i,j,hi',hj,e⟩ := IsImmersion.isImmersion_iff_exists.mp ha
  let p := (prod.fst : Sp ℂ ⨯ PSpace ι ⟶ Sp ℂ)
  let z := Sp.pt (RingHom.id ℂ)
  have : CompactSpace (p.An z) := inferInstance
  have h1 : IsOpenEmbedding (j.an (s := z) (π' := p) rfl) := j.isOpenEmbedding_an rfl
  have : LocallyCompactSpace ((j ≫ p).An z) := h1.locallyCompactSpace
  have eq : i ≫ j ≫ p = X.π := by
    rw [← Category.assoc, e]
    exact prod.lift_fst _ _
  exact (i.isClosedEmbedding_an (s := z) eq).locallyCompactSpace
#print axioms ret_ratPt_compact_local
end Positive

