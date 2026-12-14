import Q474.Geometry.ChartFrameTest
import Q474.Geometry.OverlapDifferential
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
noncomputable section
variable {K : Type} [Field K] (Y : SchFT K) [IsIntegral Y.X]
    (U V : Y.X.affineOpens) [Nonempty U.val] [Nonempty V.val] {n : ℕ}

theorem toFn_affineGerm (x : Y.X) (hx : x ∈ V.val) (a : Γ(Y.X,V.val)) :
    Y.X.toFn x (Y.X.germOs V.val x hx a) = affineGerm Y V a :=
  Y.X.algebraMap_germ_eq_germToFunctionField hx a

set_option maxHeartbeats 2200000 in
theorem affine_frame_test (h : SmoothN Y.π n) (w : Fin n → Γ(Y.X,U.val))
    (I J : Y.X.IdealSheafData) (z : Fin n → Γ(Y.X,V.val)) (hz : ChartOn Y.π V.val z)
    (d : Γ(Y.X,V.val)) (A : Fin n → Fin n → Γ(Y.X,V.val)) (hd : d ≠ 0)
    (he : overlapDifferential Y U V w z d A) :
    I.ideal V * Ideal.span {(Matrix.of A).det} = J.ideal V * Ideal.span {d ^ n} ↔
      ∀ x ∈ V.val, frameAt (canonical Y.π) (genericVolumeFrame h (affineGerm Y U ∘ w)) I J x := by
  let _ := Y.π.spFn.toAlgebra
  rw [affineIdealEquation_iff]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  let g := Y.X.germOs V.val x hx
  have hn : Y.X.toFn x (g d) ≠ 0 := by
    unfold g
    rw [toFn_affineGerm Y V]
    exact (map_ne_zero_iff _ (show Function.Injective (affineGerm Y V) from
      Y.X.germToFunctionField_injective V.val)).mpr hd
  have e := overlapDifferential_iff Y U V w z d A
  rw [RingHom.map_det,map_pow]
  symm
  apply chart_frame_test h _ I J x _ (hz x hx) (g d) (g.mapMatrix (Matrix.of A)) hn
  intro j
  change Y.X.toFn x (g d) • KaehlerDifferential.D K Y.X.Fn (Y.X.toFn x (g (z j))) =
    ∑ i, Y.X.toFn x (g (A i j)) • dlog K (affineGerm Y U (w i))
  simp only [g,toFn_affineGerm Y V x hx]
  exact e.mp he j

end
end Q474.Geometry
