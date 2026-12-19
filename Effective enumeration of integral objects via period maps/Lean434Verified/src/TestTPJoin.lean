import TestTPPolar
import TestFlagPositive43
import TestFlagHorizontal
import TestFlagLevi

/-! Realise the tensor filtration in the Hodge coordinates at the centre.
The polarisation is fixed while the Hodge inner product varies with `F`. -/
noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
namespace Positive.Active.Deng.TensorFlag43
open Higgs.Plucker HodgeAdapter TensorGrading GradeDet SatSingular GraphReadChart
variable {ι V : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {a : ℕ} {k : ℤ}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

/-- Contact for the actual tensor Hodge Gram determinant, with no comparison
map, auxiliary flag, or curvature hypothesis among the inputs. -/
theorem contact_tensor {F : ℂ → Flag M} (hF : HolAt F 0)
    (h : Horizontal (fun t ↦ (F t).fil) 0)
    (v : Fin a → ℂ → 𝕋)
    (ha : ∀ i, ∀ l : Dual ℂ 𝕋, AnalyticAt ℂ (fun t ↦ l (v i t)) 0)
    (hd : ∀ i, tensorFDeriv (ι := ι) (V := V) (v i) 0 1 ∈ (total ι (F 0)).piece k)
    (hm : ∀ᶠ t in 𝓝 0, ∀ i, v i t ∈ (total ι (F t)).step k)
    (hdet : (Matrix.gram ℂ (fun i ↦
      tensorHodgeCoords (F 0) ι ((total ι (F 0)).proj k (v i 0)))).det ≠ 0) :
    Contact (fun t ↦ Real.log ‖(Matrix.gram ℂ (fun i ↦
      tensorHodgeCoords (F t) ι ((total ι (F t)).proj k (v i t)))).det‖) := by
  let e := tensorHodgeCoords (F 0) ι
  let N := polarized e (F 0)
  have hp := fun t ↦ pair e (F 0) (F t)
  let U : ℂ → Flag N := fun t ↦ ⟨fun p ↦ ((total ι (F t)).step p).map e.toLinearMap,
    positive e N (F t) rfl rfl (hp t)⟩
  have hf : ∀ t p, (U t).fil p = ((total ι (F t)).step p).map e.toLinearMap :=
    fun _ _ ↦ rfl
  have hq := fun t ↦ projection e N (F t) (hp t) (U t) (hf t)
  exact contact_of_projected_gram (U := U) (F := F) e (horizontal e hF h) hf hq hp v ha hd hm hdet

#print axioms contact_tensor
end Positive.Active.Deng.TensorFlag43
end
