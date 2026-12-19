import GenusLinearSystem40
import GenusPencil40

/-! Produce the actual degree-one surjection to the projective line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6500
namespace Positive.Active.CurvePeriod
variable (Y : SchFT ℂ) [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]

theorem degree_one_of_genus_zero (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) :
    ∃ f : Y ⟶ projectiveLine, Surjective f.hom ∧
      degree (f.hom.lineMap (PSpace.relO1 (Sp ℂ) (Fin 2))) = 1 := by
  obtain ⟨L,s,t,hd,hs,ht,hpair⟩ := pair_of_genus_zero Y dim hz
  obtain ⟨f,hdom,hdeg⟩ := exists_dominant_pencil (Y := Y) dim hd hs ht hpair
  have := IsProjective.isProper Y.π
  have : IsProper (f.hom ≫ projectiveLine.π) := by rw [f.over]; infer_instance
  have := IsProper.of_comp f.hom projectiveLine.π
  exact ⟨f, inferInstance, hdeg⟩

end Positive.Active.CurvePeriod
