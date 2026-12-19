import GenusCut40
import GenusExact40
import GenusKahler40
import GenusGAGA40
import OAI.NumberTheory.Transcendence.Geo.Kahler.Projective
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Arrow

/-! Vanishing of H¹(𝒪) from the holomorphic one-forms, for a smooth
projective complex scheme. This uses no assumption on the dimension. -/
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Kahler OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace GenusCohomology40
variable (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π]

/-- Pull the projective Kähler form back through the projective embedding. -/
private theorem admits_kahler : Nonempty (KForm Y.ratPt) := by
  obtain ⟨ι, _, e, he⟩ := IsProjective.embedding (f := Y.π)
  exact ⟨(projectiveForm ι).pull _ (e.holEmbedding_of_prod Y.π).holImmersion⟩

theorem h1_of_forms (h : Subsingleton ((holDiff Y.ratPt).cdga.cx.term 1).Sections) :
    Subsingleton (Y.X.𝒪.toAbSh.H 1) := by
  have := IsProjective.isProper Y.π
  have : CompactSpace Y.ratPt := Y.π.compactSpace_an (Sp.pt (RingHom.id ℂ))
  obtain ⟨τ⟩ := admits_kahler Y
  have hc := CxSh.Log.cutH_one_subsingleton_of_sections (holDiff Y.ratPt).cdga.cx h
  exact GenusGAGA40.subsingleton_H1_of_hol Y
    (GenusExact40.subsingleton_hol_H1 Y.ratPt (GenusKahler40.vanishing_one τ hc)
      (GenusKahler40.strict_cut τ 1 2))

end GenusCohomology40
