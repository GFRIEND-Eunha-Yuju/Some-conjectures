import DengGradeNorm

/-! # Hodge length of the normalized graph tensor

A filtration step can contain grades of both signs. On this step the Hodge
Gram matrix is the polarization Gram matrix multiplied on the right by the
matrix of the grade-sign involution. Its determinant therefore has the same
modulus in any basis. Apply this to the actual graph columns, once per block.
-/
noncomputable section
open Module OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker TensorBlocks HodgeAdapter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M} {p : ℤ}

section Step
variable (Q : Flag M) (p : ℤ)

/-- The grade-sign operator preserves every filtration step: all projections
below that step vanish on it. -/
def stepSign : Q.fil p →ₗ[ℂ] Q.fil p :=
  (∑ i ∈ M.steps, (sg i : ℂ) • (Q.Q i).toLinearMap).restrict (by
    intro x hx
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rcases le_or_gt p i with h | h
    · exact Q.pos.anti h (Q.Q_mem i x).1
    · rw [Flag.Q, sub_apply, Q.P_eq (Q.pos.anti h.le hx),
        Q.P_eq (Q.pos.anti (show i + 1 ≤ p by omega) hx), sub_self]
      exact zero_mem _)

theorem stepSign_apply (x : Q.fil p) :
    (stepSign Q p x : V) = ∑ i ∈ M.steps, (sg i : ℂ) • Q.Q i x := by
  simp only [stepSign, LinearMap.restrict_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe]

theorem stepSign_comp : stepSign Q p ∘ₗ stepSign Q p = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change (stepSign Q p (stepSign Q p x) : V) = (x : V)
  have h (i : ℤ) (hi : i ∈ M.steps) :
      Q.Q i (stepSign Q p x) = (sg i : ℂ) • Q.Q i x := by
    simp only [stepSign_apply, map_sum, map_smul, fun j ↦ Q_on_grade Q i (Q.Q_mem j x)]
    simp [hi]
  rw [stepSign_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) (Q.sum_Q x)
  rw [h i hi, smul_smul, ← Complex.ofReal_mul, sg_mul_self, Complex.ofReal_one, one_smul]

theorem norm_det_stepSign : ‖LinearMap.det (stepSign Q p)‖ = 1 := by
  have h : LinearMap.det (stepSign Q p) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, stepSign_comp, LinearMap.det_id]
  rcases sq_eq_one_iff.mp h with he | he <;> simp [he]

theorem inner_hodgeCoords_step (x : V) (y : Q.fil p) :
    inner ℂ (hodgeCoords Q x) (hodgeCoords Q y) = M.h x (stepSign Q p y) := by
  refine (SatSingular.GramPolar.inner_hodge Q (hodgeCoords Q).toLinearMap
    (norm_hodgeCoords Q) x y).trans ?_
  simp only [stepSign_apply, map_sum, map_smul, smul_eq_mul, fun i ↦ Q.h_Q' x (Q.Q_mem i y)]

end Step

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The second slot of the polarization is linear. In a non-adapted basis
the matrix multiplying the polarization Gram matrix need not be diagonal. -/
theorem gram_hodgeCoords_step (a : Basis ι ℂ (Q.fil p)) :
    Matrix.gram ℂ (fun j ↦ hodgeCoords Q (a j)) =
      hGram M a * LinearMap.toMatrix a a (stepSign Q p) := by
  ext i j
  rw [Matrix.gram_apply, inner_hodgeCoords_step, Matrix.mul_apply]
  symm
  simpa only [hGram, Matrix.of_apply, LinearMap.toMatrix_apply, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg (fun v : Q.fil p ↦ M.h (a i) (v : V)) (a.sum_repr (stepSign Q p (a j)))

theorem norm_det_gram_hodgeCoords_step (a : Basis ι ℂ (Q.fil p)) :
    ‖(Matrix.gram ℂ (fun j ↦ hodgeCoords Q (a j))).det‖ = ‖(hGram M a).det‖ := by
  rw [gram_hodgeCoords_step, Matrix.det_mul, LinearMap.det_toMatrix, norm_mul,
    norm_det_stepSign, mul_one]

/-- The graph basis can be reindexed without changing the determinant. -/
theorem gram_det_re_graphFrame (hq : Q ∈ B.hood) (p : ℤ) {l : ℕ}
    (f : Fin l ≃ Fin (stepRank B p)) :
    (Matrix.gram ℂ (fun j ↦ hodgeCoords Q (graphFrame B Q p (f j)))).det.re =
      ‖(graphGram B Q p).det‖ := by
  rw [gram_det_re_eq_norm]
  simpa only [graphBasis_apply, det_hGram_graphBasis] using
    norm_det_gram_hodgeCoords_step (graphBasis hq p f)

variable (n : ℕ) (s : Finset ℤ) {r : ℤ → ℕ}
    (hb : ∀ j, r j = stepRank B j) (hq : Q ∈ B.hood)
include hq

theorem blockScale_graphTensor_ne_zero :
    blockScale (graphSizes n s r) • graphTensor n s hb Q ≠ 0 :=
  smul_ne_zero (blockScale_ne_zero _) (graphTensor_ne_zero n s hb hq)

theorem tensorHodgeNorm_blockScale_graphTensor_pos :
    0 < tensorHodgeNorm Q (blockScale (graphSizes n s r) • graphTensor n s hb Q) := by
  rw [tensorHodgeNorm, norm_pos_iff, ne_eq, LinearEquiv.map_eq_zero_iff]
  exact blockScale_graphTensor_ne_zero n s hb hq

/-- Each copy of each step is normalized by the inverse square root of
its rank factorial, so its squared length contributes just one determinant. -/
theorem tensorHodgeNorm_sq_blockScale_graphTensor :
    tensorHodgeNorm Q (blockScale (graphSizes n s r) • graphTensor n s hb Q) ^ 2 =
      ‖∏ p ∈ s, (graphGram B Q p).det‖ ^ n := by
  rw [tensorHodgeNorm_eq, graphTensor, ← normalizedMultiAlt_eq_smul,
    map_normalizedMultiAlt, norm_sq_normalizedMultiAlt]
  calc
    _ = ∏ a : Fin n × s, ‖(graphGram B Q a.2).det‖ :=
      Finset.prod_congr rfl fun a _ ↦ gram_det_re_graphFrame hq a.2 (finCongr (hb a.2))
    _ = _ := by
      rw [Fintype.prod_prod_type]
      change (∏ _ : Fin n, ∏ p : s, ‖(graphGram B Q p).det‖) = _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_coe_sort s (fun p ↦ ‖(graphGram B Q p).det‖), norm_prod]

/-- The actual graph tensor on the half-open window realizes the tail metric.
No assumption on the lower endpoint or on positivity of the ranks is needed. -/
theorem graph_hodge_sq :
    tensorHodgeNorm Q (blockScale (graphSizes n (Finset.Ioc M.lo M.hi) r) •
      graphTensor n (Finset.Ioc M.lo M.hi) hb Q) ^ 2 = tailMetric B Q ^ n :=
  tensorHodgeNorm_sq_blockScale_graphTensor n (Finset.Ioc M.lo M.hi) hb hq

end Positive.Active.Deng.GradeDet
end
