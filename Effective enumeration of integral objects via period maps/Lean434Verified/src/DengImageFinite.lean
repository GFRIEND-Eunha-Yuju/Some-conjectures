import DengImageSheaf

/-! # Finite presentation of the contracted sheaf, without a bundle assumption -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {K M : ModSh.{0,0,0} X.𝒪} {H : X.Line}

theorem sliceSheaf_fp (hK : K.FP) (hM : M.VB) (u : H.toMod.Hom (K.tensor M)) :
    (sliceSheaf hM u).FP := by
  have hsrc : (cotDual hM).FP := (dual_vbOfRank (rank_of_vb hM)).vb.fp
  let c := contractCoeff hM u
  have hqc := ModSh.QC.range c hsrc.qc (hK.twist H⁻¹).qc
  have hfp : c.range.mod.FP := by
    refine ModSh.FP.of_surj_qc (c.codRestrict c.range (fun _ v => ⟨v,rfl⟩)) ?_ hsrc hqc
    rintro x ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  exact hfp.twist H

#print axioms sliceSheaf_fp
end Positive.Active.Deng
end
