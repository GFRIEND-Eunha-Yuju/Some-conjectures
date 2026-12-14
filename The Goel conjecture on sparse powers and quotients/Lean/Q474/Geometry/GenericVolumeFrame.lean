import Q474.Geometry.VolumeMinor
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
noncomputable section

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    {π : X ⟶ Sp K} {n : ℕ} (h : SmoothN π n)

def genericVolumeFrame (w : Fin n → X.Fn) : X.Fn :=
  h.genericVolume w / ∏ i, w i

theorem chartOn_generic {U : X.Opens} (hU : (U : Set X).Nonempty)
    (w : Fin n → Γ(X,U)) (hw : ChartOn π U w) :
    π.Chart (genericPoint X) (fun i => X.germOs U (genericPoint X)
      ((genericPoint_specializes hU.choose).mem_open U.isOpen hU.choose_spec) (w i)) :=
  hw _ ((genericPoint_specializes hU.choose).mem_open U.isOpen hU.choose_spec)

theorem genericVolume_ne_zero (w : Fin n → X.Fn) (hw : π.Chart (genericPoint X) w) :
    h.genericVolume w ≠ 0 := by
  exact (show IsUnit (h.genericVolume w) from h.volume_chart hw).ne_zero

theorem genericVolumeFrame_ne_zero (w : Fin n → X.Fn)
    (hw : π.Chart (genericPoint X) w) (hw0 : ∀ i, w i ≠ 0) :
    genericVolumeFrame h w ≠ 0 :=
  div_ne_zero (genericVolume_ne_zero h w hw)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hw0 i)

include h in
theorem genericChart_ne_zero (w : Fin n → X.Fn) (hw : π.Chart (genericPoint X) w)
    (i : Fin n) : w i ≠ 0 := by
  let _ := π.spFn.toAlgebra
  obtain ⟨b,c,_,hb⟩ := h.genericVolume_det
  intro hi
  apply genericVolume_ne_zero h w hw
  rw [hb,b.det.map_coord_zero i (by simp [hi]),mul_zero]

theorem genericVolumeFrame_of_chart_ne_zero (w : Fin n → X.Fn)
    (hw : π.Chart (genericPoint X) w) : genericVolumeFrame h w ≠ 0 :=
  genericVolumeFrame_ne_zero h w hw (genericChart_ne_zero h w hw)

set_option maxHeartbeats 1500000 in
theorem genericVolumeFrame_change (w z : Fin n → X.Fn) (d : X.Fn)
    (A : Matrix (Fin n) (Fin n) X.Fn) :
    letI := π.spFn.toAlgebra
    (∀ j, d • KaehlerDifferential.D K X.Fn (z j) = ∑ i, A i j • dlog K (w i)) →
    d ^ n * h.genericVolume z = A.det * genericVolumeFrame h w := by
  let _ := π.spFn.toAlgebra
  intro he
  obtain ⟨b,c,_,hb⟩ := h.genericVolume_det
  have hv := volume_minor_det b (KaehlerDifferential.D K X.Fn ∘ z)
    (fun i => dlog K (w i)) d A he
  have hw := b.det.map_smul_univ (fun i => (w i)⁻¹) (KaehlerDifferential.D K X.Fn ∘ w)
  rw [Finset.prod_inv_distrib,smul_eq_mul] at hw
  unfold dlog at hv
  rw [show b.det (fun i => (w i)⁻¹ • KaehlerDifferential.D K X.Fn (w i)) = _ from hw] at hv
  rw [genericVolumeFrame,hb,hb,div_eq_mul_inv]
  linear_combination c * hv

include h in
theorem genericVolumeFrame_det_ne_zero (w z : Fin n → X.Fn) (d : X.Fn)
    (A : Matrix (Fin n) (Fin n) X.Fn) (hz : π.Chart (genericPoint X) z) (hd : d ≠ 0) :
    letI := π.spFn.toAlgebra
    (∀ j, d • KaehlerDifferential.D K X.Fn (z j) = ∑ i, A i j • dlog K (w i)) →
    A.det ≠ 0 := by
  let _ := π.spFn.toAlgebra
  intro he ha
  have hv := genericVolumeFrame_change h w z d A he
  rw [ha,zero_mul] at hv
  exact mul_ne_zero (pow_ne_zero _ hd) (genericVolume_ne_zero h z hz) hv

end
end Q474.Geometry
