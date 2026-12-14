import Q474.Geometry.FrameSearch
import Q474.Geometry.LineAnswers

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry IsProjective.isProper
attribute [local effect] shapeN targetData targetArity shapes projData finShape_data
variable {K : Type} [Field K] [NumberField K] {Y : SchFT K} [IsIntegral Y.X]
    [Smooth Y.π] [IsProjective Y.π] {t : Shape} {n m : ℕ}

def lineSearch (J : Y.X.IdealSheafData) (g : Y ⟶ target t (base (Sp K)))
    (r : projectiveArrow Y n) (u : projectiveArrow Y m) : Prop :=
  ∃ (a : Fin n) (b : Fin m) (U : Y.X.affineOpens) (l : ℕ) (w : Fin l → Γ(Y.X,U.val)),
    idealNonzero (coordinateIdeal r a) ∧ idealNonzero (coordinateIdeal u b) ∧
    Nonempty U.val ∧ ChartOn Y.π U.val w ∧
    frameSearch g U w (coordinateIdeal r a) (J * coordinateIdeal u b)

private theorem cuts_replace {X : Scheme.{0}} {I H : X.IdealSheafData} {L : X.Line} {s : X.Raw}
    (e : I = H) (h : Cuts H L s) : Cuts I L s := by
  cases e
  exact h

set_option maxHeartbeats 250000 in
theorem lineSearch_iff (J : Y.X.IdealSheafData) (g : Y ⟶ target t (base (Sp K)))
    (r : projectiveArrow Y n) (u : projectiveArrow Y m)
    (hg : IsClosedImmersion g.hom) (nc : HasNormalCrossings J) :
    lineSearch J g r u ↔ lineTest J r u := by
  obtain ⟨hn,he⟩ := (normalCrossings_iff Y.π J).mp nc
  have he' : J = boundaryIdeal (J.support : Set Y.X) := he
  have hc := hn.isCartier
  have hb := cuts_boundary hc
  have bn : Y.X.atGen (boundarySection (J.support : Set Y.X)) ≠ 0 :=
    nonZeroDivisors.ne_zero (hb.regular hc (genericPoint Y.X))
  have H (a : Fin n) (b : Fin m) (U : Y.X.affineOpens) (l : ℕ) (w : Fin l → Γ(Y.X,U.val))
      (ha : idealNonzero (coordinateIdeal r a)) (hu : idealNonzero (coordinateIdeal u b))
      (hU : Nonempty U.val) (hw : ChartOn Y.π U.val w) :
      frameSearch g U w (coordinateIdeal r a) (J * coordinateIdeal u b) ↔ lineTest J r u := by
    letI := hU
    have ho : (U.val : Set Y.X).Nonempty := ⟨_,(Classical.arbitrary U.val).property⟩
    have h := smoothN_of_chartOn (Y := Y) ho w hw
    have hω := genericVolumeFrame_of_chart_ne_zero h (affineGerm Y U ∘ w) (chartOn_generic ho w hw)
    rw [frameSearch_iff g U h w hw]
    have hb' : Cuts J (boundaryLine J.support) (boundarySection J.support) :=
      cuts_replace he' hb
    unfold lineTest logCanonical
    have er : arrowLine r = coordLine r := rfl
    have eu : arrowLine u = coordLine u := rfl
    rw [er,eu]
    exact frameRatio_iff g hg (canonical Y.π) _ hω (coordinateCuts r a) (coordinateCuts u b)
      hb' ha hu bn
  constructor
  · rintro ⟨a,b,U,l,w,ha,hu,hU,hw,hf⟩
    exact (H a b U l w ha hu hU hw).mp hf
  · intro h
    obtain ⟨a,ha⟩ := exists_coordinate_nonzero r
    obtain ⟨b,hu⟩ := exists_coordinate_nonzero u
    obtain ⟨l,hl⟩ := constRdim Y.π
    obtain ⟨U,w,hx,_,hw⟩ := exists_affine_chart (Y := Y)
      (show SmoothN Y.π l from ⟨inferInstance,hl⟩) (genericPoint Y.X)
    have hU : Nonempty U.val := ⟨⟨_,hx⟩⟩
    exact ⟨a,b,U,l,w,ha,hu,hU,hw,(H a b U l w ha hu hU hw).mpr h⟩

end
end Q474.Geometry
