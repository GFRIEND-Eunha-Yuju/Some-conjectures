import Q474.Geometry.DifferentialZero
import Q474.Geometry.VolumeMinor
open AlgebraicGeometry AlgebraicGeometry.SFT
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open AGFrame
noncomputable section

theorem differential_row {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}
    (f : Fin n → F) (z d : F) (u : Fin n → F) :
    d • KaehlerDifferential.D K F z = ∑ i, u i • dlog K (f i) ↔
    Finsupp.single z d - ∑ i, Finsupp.single (f i) (u i * (f i)⁻¹) ∈
      KaehlerDifferential.kerTotal K F := by
  rw [← KaehlerDifferential.kerTotal_eq,LinearMap.mem_ker,map_sub,sub_eq_zero]
  simp only [map_sum,Finsupp.linearCombination_single,dlog,mul_smul]

set_option maxHeartbeats 2000000 in
theorem differential_matrix_semi :
    Can (EFIELD K F, ALL [Algebra K F], getE (algebraMap K F) ⟶ₑ
      INPUT (n : ℕ) (f z : Fin n → F) (d : F) (u : Fin n → Fin n → F),
      semi (∀ j, d • KaehlerDifferential.D K F (z j) = ∑ i, u i j • dlog K (f i))) := by
  eff_intro' K F n f z d u
  simp only [differential_row,sub_eq_add_neg]
  eff [differential_zero_semi]

end
end Q474.Geometry
