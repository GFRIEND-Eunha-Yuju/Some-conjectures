import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections

open AlgebraicGeometry Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace GenusGAGA40

/-- Descend vanishing of the first holomorphic structure sheaf cohomology by GAGA. -/
theorem subsingleton_H1_of_hol (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π]
    (h : Subsingleton ((HolSheaf Y.ratPt).toAbSh.H 1)) :
    Subsingleton (Y.X.𝒪.toAbSh.H 1) := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  have bc := (comparison Y cxPt).module _ Y.X.𝒪.vb_self.fp (Y.π.anHolMap cxPt).isBC_toMod 1
  let := Y.X.𝒪.self.scalar Y.π.spSections
  let := (HolSheaf Y.ratPt).self.scalar (HolSheaf Y.ratPt).holScalar
  have bij := bc.bijective (by rw [cxPt, Sp.toRingHom_pt]; exact bijective_id)
  exact ⟨fun x y ↦ bij.1 (@Subsingleton.elim _ h _ _)⟩

end GenusGAGA40
