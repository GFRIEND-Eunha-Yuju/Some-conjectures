import Q474.Geometry.FrameCover
import Q474.Geometry.FrameRatioTest

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
variable {K : Type} [Field K] {Y : SchFT K} [IsIntegral Y.X] {t : Shape}

def frameSearch (g : Y ⟶ target t (base (Sp K))) (U : Y.X.affineOpens) {n : ℕ}
    (w : Fin n → Γ(Y.X,U.val)) (I J : Y.X.IdealSheafData) : Prop :=
  ∃ (d : ℕ) (p q : MvPolynomial (Fin t.n) K), 0 < d ∧
    ∃ (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d),
      idealNonzero (polynomialIdeal g p hp) ∧ idealNonzero (polynomialIdeal g q hq) ∧
      frameCover Y U w (I * polynomialIdeal g p hp) (J * polynomialIdeal g q hq)

theorem frameSearch_iff (g : Y ⟶ target t (base (Sp K))) (U : Y.X.affineOpens)
    [Nonempty U.val] {n : ℕ} (h : SmoothN Y.π n)
    (w : Fin n → Γ(Y.X,U.val)) (hw : ChartOn Y.π U.val w) (I J : Y.X.IdealSheafData) :
    frameSearch g U w I J ↔
      frameRatio g (canonical Y.π) (genericVolumeFrame h (affineGerm Y U ∘ w)) I J := by
  simp only [frameSearch,frameRatio,frameCover_iff Y U h w hw]

attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData homogeneous_semi polynomialIdeal_data semi_idealNonzero
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 3000000 in
theorem semi_frameSearch :
    Can (EFIELD k, ESCH k V, INPUT (t : Shape) (g : V ⟶ target t (base (Sp k)))
      (U : V.X.affineOpens) (n : ℕ) (w : Fin n → Γ(V.X,U.val)) (I J : V.X.IdealSheafData), ALL (_ : IsIntegral V.X), semi (frameSearch g U w I J)) := by
  eff_intro' k V t g U n w I J hi
  eff_have : enumerate (MvPolynomial (Fin t.n) k)
  · eff_change enumerate (AddMonoidAlgebra k (Fin t.n →₀ ℕ))
    eff
  eff_have : INPUT (d : ℕ) (p q : MvPolynomial (Fin t.n) k),
      semi (∃ (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d),
        idealNonzero (polynomialIdeal g p hp) ∧ idealNonzero (polynomialIdeal g q hq) ∧
        frameCover V U w (I * polynomialIdeal g p hp) (J * polynomialIdeal g q hq))
  · eff_intro d p q
    eff_apply can_semi_exists_proof
    · eff
    eff_intro hp
    eff_apply can_semi_exists_proof
    · eff
    eff_intro hq
    eff_apply can_semi_and
    · eff_apply semi_idealNonzero k V (polynomialIdeal g p hp) hi <;> eff
    eff_intro _
    eff_apply can_semi_and
    · eff_apply semi_idealNonzero k V (polynomialIdeal g q hq) hi <;> eff
    eff_intro _
    eff_apply semi_frameCover k V U n w (I * polynomialIdeal g p hp) (J * polynomialIdeal g q hq) <;> eff
  unfold frameSearch
  eff

end
end Q474.Geometry
