import Q474.Geometry.SectionRatio
import Q474.Geometry.IdealNonzero
import Q474.Geometry.EquationSearch

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
open ProjectiveTest AGFrame
noncomputable section
variable {K : Type} [Field K] {Y : SchFT K} [IsIntegral Y.X] {t : Shape}
    {L M : Y.X.Line} {s u : Y.X.Raw}

def idealRatio (g : Y ⟶ target t (base (Sp K))) (I J : Y.X.IdealSheafData) : Prop :=
  ∃ (d : ℕ) (p q : MvPolynomial (Fin t.n) K), 0 < d ∧
    ∃ (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d),
      idealNonzero (polynomialIdeal g p hp) ∧ idealNonzero (polynomialIdeal g q hq) ∧
      I * polynomialIdeal g p hp ≤ J * polynomialIdeal g q hq

theorem idealRatio_iff (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    {I J : Y.X.IdealSheafData} (hs : Cuts I L s) (hu : Cuts J M u)
    (hi : idealNonzero I) (hj : idealNonzero J) :
    idealRatio g I J ↔ Eff (L/M) := by
  rw [section_ratio_iff g hg hs.reg hu.reg ((idealNonzero_iff hs).mp hi)
    ((idealNonzero_iff hu).mp hj)]
  unfold idealRatio
  refine exists_congr fun d => exists_congr fun p => exists_congr fun q => and_congr_right fun _ => ?_
  have eq (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) :
      I * polynomialIdeal g p hp ≤ J * polynomialIdeal g q hq ↔
      ∀ x : Y.X, u x * polySection g q x ∣ s x * polySection g p x := by
    rw [Scheme.IdealSheafData.le_iff_stalk]
    simp only [Scheme.IdealSheafData.stalk_mul,hs.stalk,hu.stalk,polynomialIdeal_stalk,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_span_singleton,polySection]
  constructor
  · rintro ⟨hp,hq,h₁,h₂,h₃⟩
    exact ⟨hp,hq,(idealNonzero_iff_span (polynomialIdeal_stalk g p hp)).mp h₁,
      (idealNonzero_iff_span (polynomialIdeal_stalk g q hq)).mp h₂,(eq hp hq).mp h₃⟩
  · rintro ⟨hp,hq,h₁,h₂,h₃⟩
    exact ⟨hp,hq,(idealNonzero_iff_span (polynomialIdeal_stalk g p hp)).mpr h₁,
      (idealNonzero_iff_span (polynomialIdeal_stalk g q hq)).mpr h₂,(eq hp hq).mpr h₃⟩

attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData homogeneous_semi polynomialIdeal_data semi_idealNonzero
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 3000000 in
theorem semi_idealRatio :
    Can (EFIELD k, ESCH k V, INPUT (t : Shape) (g : V ⟶ target t (base (Sp k)))
      (I J : V.X.IdealSheafData), ALL (_ : IsIntegral V.X), semi (idealRatio g I J)) := by
  eff_intro' k V t g I J hi
  eff_have : enumerate (MvPolynomial (Fin t.n) k)
  · eff_change enumerate (AddMonoidAlgebra k (Fin t.n →₀ ℕ))
    eff
  eff_have : INPUT (d : ℕ) (p q : MvPolynomial (Fin t.n) k),
      semi (∃ (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d),
        idealNonzero (polynomialIdeal g p hp) ∧ idealNonzero (polynomialIdeal g q hq) ∧
        I * polynomialIdeal g p hp ≤ J * polynomialIdeal g q hq)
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
    eff
  unfold idealRatio
  eff

end
end Q474.Geometry
