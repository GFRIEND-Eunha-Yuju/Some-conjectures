import Q474.Geometry.VolumeIdentity
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry

theorem volume_minor_det {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Module.Basis (Fin n) F V) (v w : Fin n → V)
    (d : F) (U : Matrix (Fin n) (Fin n) F)
    (eq : ∀ j, d • v j = ∑ i, U i j • w i) :
    d ^ n * b.det v = b.det w * U.det := by
  have hm : b.toMatrix (fun j => d • v j) = b.toMatrix w * U := by
    ext l j
    simp only [Module.Basis.toMatrix_apply,eq,map_sum,Finsupp.finsetSum_apply,
      map_smul,Finsupp.smul_apply,smul_eq_mul,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have he := b.det.map_smul_univ (fun _ => d) v
  rw [b.det_apply,hm,Matrix.det_mul] at he
  simpa [b.det_apply] using he.symm

set_option maxHeartbeats 1800000 in
theorem volume_minor {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    {π : X ⟶ Sp K} {D : Set X} {n : ℕ} (h : SNCN π D n)
    (f z : Fin n → X.Fn) (s d : X.Fn) (U : Matrix (Fin n) (Fin n) X.Fn)
    (hf : ∀ i, f i ≠ 0)
    (hs : X.atGen h.sectionIncl * h.dim.genericVolume f = (∏ i, f i) * s) :
    letI := π.spFn.toAlgebra
    (∀ j, d • KaehlerDifferential.D K X.Fn (z j) = ∑ i, U i j • dlog K (f i)) →
    d ^ n * (X.atGen h.sectionIncl * h.dim.genericVolume z) = s * U.det := by
  let _ := π.spFn.toAlgebra
  intro he
  obtain ⟨b,c,_,hb⟩ := h.dim.genericVolume_det
  have hv := volume_minor_det b (KaehlerDifferential.D K X.Fn ∘ z)
    (fun i => dlog K (f i)) d U he
  have hw := b.det.map_smul_univ (fun i => (f i)⁻¹) (KaehlerDifferential.D K X.Fn ∘ f)
  have hr : X.atGen h.sectionIncl * (c * b.det (fun i => dlog K (f i))) = s := by
    rw [hb] at hs
    change X.atGen h.sectionIncl * (c * _) = _ at hs
    rw [Finset.prod_inv_distrib] at hw
    unfold dlog
    rw [show b.det (fun i => (f i)⁻¹ • KaehlerDifferential.D K X.Fn (f i)) = _ from hw]
    rw [smul_eq_mul, ← mul_assoc, mul_left_comm _ (∏ i, f i)⁻¹, mul_assoc _ c, hs,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hf i)]
  rw [hb,← hr]
  linear_combination X.atGen h.sectionIncl * c * hv

end Q474.Geometry
