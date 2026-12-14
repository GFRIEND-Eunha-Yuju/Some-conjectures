import Q474.Geometry.FrameAt
import Q474.Geometry.CoordinateProducts

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
variable {K : Type} [Field K] {Y : SchFT K} [IsIntegral Y.X] {t : Shape}
    {L M B : Y.X.Line} {s u b : Y.X.Raw} {I J H : Y.X.IdealSheafData}

def frameRatio (g : Y ⟶ target t (base (Sp K))) (C : Y.X.Line) (ω : Y.X.Fn)
    (I J : Y.X.IdealSheafData) : Prop :=
  ∃ (d : ℕ) (p q : MvPolynomial (Fin t.n) K), 0 < d ∧
    ∃ (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d),
      idealNonzero (polynomialIdeal g p hp) ∧ idealNonzero (polynomialIdeal g q hq) ∧
      ∀ x, frameAt C ω (I * polynomialIdeal g p hp) (J * polynomialIdeal g q hq) x

set_option maxHeartbeats 1800000 in
theorem frameRatio_iff (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (C : Y.X.Line) (ω : Y.X.Fn) (hw : ω ≠ 0)
    (hs : Cuts I L s) (hu : Cuts J M u) (hb : Cuts H B b)
    (hi : idealNonzero I) (hj : idealNonzero J) (bn : Y.X.atGen b ≠ 0) :
    frameRatio g C ω I (H * J) ↔ L.Isomorphic (C * B * M) := by
  have sn := (idealNonzero_iff hs).mp hi
  have un := (idealNonzero_iff hu).mp hj
  have c := div_ne_zero sn (mul_ne_zero (mul_ne_zero hw bn) un)
  rw [show L.Isomorphic (C * B * M) ↔ (C * B * M).Isomorphic L from
    ⟨fun h => h.symm,fun h => h.symm⟩,isomorphic_ratio g hg _ _ _ c]
  unfold frameRatio
  refine exists_congr fun d => exists_congr fun p => exists_congr fun q => and_congr_right fun _ => ?_
  have eq (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
      (qn : Y.X.atGen (polySection g q) ≠ 0) (x : Y.X) :=
    frameAt_iff (C := C) (I := I * polynomialIdeal g p hp) (J := H * J * polynomialIdeal g q hq)
      hs.reg hu.reg hb.reg ((PSpace.reg_poly hp.rename_isHomogeneous).pull g.hom)
      ((PSpace.reg_poly hq.rename_isHomogeneous).pull g.hom) un bn qn ω hw x
      (by rw [Scheme.IdealSheafData.stalk_mul,hs.stalk,polynomialIdeal_stalk,
        Ideal.span_singleton_mul_span_singleton])
      (by simp only [Scheme.IdealSheafData.stalk_mul,hb.stalk,hu.stalk,polynomialIdeal_stalk,
        Ideal.span_singleton_mul_span_singleton])
  constructor
  · rintro ⟨hp,hq,h₁,h₂,h₃⟩
    have qn := (idealNonzero_iff_span (polynomialIdeal_stalk g q hq)).mp h₂
    exact ⟨hp,hq,(idealNonzero_iff_span (polynomialIdeal_stalk g p hp)).mp h₁,qn,
      fun x => (eq hp hq qn x).mpr (h₃ x)⟩
  · rintro ⟨hp,hq,h₁,h₂,h₃⟩
    exact ⟨hp,hq,(idealNonzero_iff_span (polynomialIdeal_stalk g p hp)).mpr h₁,
      (idealNonzero_iff_span (polynomialIdeal_stalk g q hq)).mpr h₂,
      fun x => (eq hp hq h₂ x).mp (h₃ x)⟩

end
end Q474.Geometry
