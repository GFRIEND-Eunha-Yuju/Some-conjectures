import Q474.Geometry.AffineFrameTest
import Q474.Geometry.ChartClear
import Q474.Geometry.ChartExistence
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CoordTest

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open GeomTest
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] semi_cov semi_affine_nonempty semi_overlapDifferential semi_affineIdealEquation
variable {K : Type} [Field K] (Y : SchFT K) [IsIntegral Y.X]
    (U : Y.X.affineOpens) {n : ℕ}

def frameCover (w : Fin n → Γ(Y.X,U.val)) (I J : Y.X.IdealSheafData) : Prop :=
  AffCover Y ⊤ fun V => Nonempty V.val ∧
    ∃ (z : Fin n → Γ(Y.X,V.val)) (d : Γ(Y.X,V.val)) (A : Fin n → Fin n → Γ(Y.X,V.val)),
      ChartOn Y.π V.val z ∧ d ≠ 0 ∧ overlapDifferential Y U V w z d A ∧
      I.ideal V * Ideal.span {(Matrix.of A).det} = J.ideal V * Ideal.span {d ^ n}

set_option maxHeartbeats 3000000 in
theorem frameCover_iff [Nonempty U.val] (h : SmoothN Y.π n)
    (w : Fin n → Γ(Y.X,U.val)) (hw : ChartOn Y.π U.val w) (I J : Y.X.IdealSheafData) :
    frameCover Y U w I J ↔
      ∀ x, frameAt (canonical Y.π) (genericVolumeFrame h (affineGerm Y U ∘ w)) I J x := by
  constructor
  · intro H x
    obtain ⟨V,hx,hV,z,d,A,hz,hd,he,hi⟩ := H x trivial
    letI := hV
    exact (affine_frame_test Y U V h w I J z hz d A hd he).mp hi x hx
  · intro H x _
    obtain ⟨V,z,hx,_,hz⟩ := exists_affine_chart h x
    letI : Nonempty V.val := ⟨⟨x,hx⟩⟩
    have hg : Y.π.Chart (genericPoint Y.X) (affineGerm Y U ∘ w) :=
      chartOn_generic (show (U.val : Set Y.X).Nonempty from
        ⟨_,(Classical.arbitrary U.val).property⟩) w hw
    let _ := Y.π.spFn.toAlgebra
    obtain ⟨d,A,hd,he⟩ := chart_clear h _ hg V z
    have hh := (overlapDifferential_iff Y U V w z d A).mpr he
    exact ⟨V,hx,inferInstance,z,d,A,hz,hd,hh,
      (affine_frame_test Y U V h w I J z hz d A hd hh).mpr (fun y _ => H y)⟩

set_option maxHeartbeats 3000000 in
theorem semi_frameCover :
    Can (EFIELD k, ESCH k X, INPUT (U : X.X.affineOpens) (m : ℕ)
      (w : Fin m → Γ(X.X,U.val)) (I J : X.X.IdealSheafData),
      ALL [IsIntegral X.X], semi (frameCover X U w I J)) := by
  eff_intro' k X U m w I J
  unfold frameCover
  eff_have : INPUT V : X.X.affineOpens, decEqE Γ(X.X,V.val)
  · eff_intro V
    eff_apply affine_decEq k X V <;> eff
  eff

end
end Q474.Geometry
