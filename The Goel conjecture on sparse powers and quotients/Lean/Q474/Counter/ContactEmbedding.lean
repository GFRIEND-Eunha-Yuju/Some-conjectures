import Q474.Geometry.ChartContact

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective Q474.Geometry
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

abbrev ContactEmbedding {K : Type} [Field K] (Y : SchFT K) :=
  Σ s : Shape, Y ⟶ target s (base (Sp K))

set_option maxHeartbeats 1800000 in
theorem effective_contact_embedding :
    Can (EFIELD K, ESCH K Y, ALL _ : IsProjective Y.π,
      FIND e : ContactEmbedding Y, IsClosedImmersion e.2.hom) := by
  eff_intro' K Y hY
  have hex : ∃ e : ContactEmbedding Y, IsClosedImmersion e.2.hom := by
    obtain ⟨s,g,_,hg⟩ := (embed_iff Y.toBase @IsClosedImmersion).mp hY.embedding
    exact ⟨⟨s,g⟩,hg⟩
  eff_apply can_search (ContactEmbedding Y) (fun e => IsClosedImmersion e.2.hom) hex
  · unfold ContactEmbedding
    eff
  · eff_intro e
    eff

end
end Q474.Counter
