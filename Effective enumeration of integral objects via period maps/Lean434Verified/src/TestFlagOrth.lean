import PMKerGram42

noncomputable section
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

namespace Positive.Active.Deng.TensorFlag43
open HodgeAdapter GraphReadChart GradeDet PiTensorProduct

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

/-- Distinct total Hodge weights are orthogonal in the tensor Hodge metric. -/
theorem orth (B : Flag M) {p q : ℤ} (hpq : p ≠ q) {v w : 𝕋}
    (hv : v ∈ (total ι B).piece p) (hw : w ∈ (total ι B).piece q) :
    inner ℂ (tensorHodgeCoords B ι v) (tensorHodgeCoords B ι w) = 0 := by
  change v ∈ tensorWeightSpace ι id B.grade p at hv
  change w ∈ tensorWeightSpace ι id B.grade q at hw
  unfold tensorWeightSpace at hv hw
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂, add_zero]
  | smul _ _ _ h => simp only [map_smul, inner_smul_left, h, mul_zero]
  | mem _ hx =>
    obtain ⟨a, x, ha, hx, rfl⟩ := hx
    induction hw using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂, add_zero]
    | smul _ _ _ h => simp only [map_smul, inner_smul_right, h, mul_zero]
    | mem _ hy =>
      obtain ⟨b, y, hb, hy, rfl⟩ := hy
      have hab : a ≠ b := by
        rintro rfl
        exact hpq (ha.symm.trans hb)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      refine (tensorHodgeCore_inner_tprod B x y).trans ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.sum_eq_zero fun k _ ↦ ?_)
      rw [Q_on_grade B k (hx i), Q_on_grade B k (hy i)]
      rcases eq_or_ne k (a i) with rfl | hk
      · simp [hi]
      · simp [hk]

end Positive.Active.Deng.TensorFlag43
end
