import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

namespace OAI.NumberTheory.Transcendence.CxSh.Log

/-- The first hypercohomology of the cut at one vanishes if the degree-one
term has no nonzero global sections. -/
theorem cutH_one_subsingleton_of_sections {S : Site} (T : CxSh.{0} S)
    (h : Subsingleton (T.term 1).Sections) :
    Subsingleton ((T.cut 1).cx.Rsections.H 1) := by
  refine Cx.zero_of_exact_zero
    ((CxSh.cut.shortExact T (i := 1) (j := 2) rfl).rg.les.mid 1) ?_ ?_
  · exact (CxSh.cut.isGE (X := T) (n := 2)).Rsections.H 1 (by decide)
  · letI := h
    exact ((T.term 1).sectionEquiv 1).surjective.subsingleton

end OAI.NumberTheory.Transcendence.CxSh.Log
