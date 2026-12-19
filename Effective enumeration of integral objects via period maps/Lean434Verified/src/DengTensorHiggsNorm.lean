import DengGradeNorm
import DengTensorRealization
import DengTensorLowering

/-! # The Hodge operator bound for the tensor Higgs field

Split Hilbert coordinates at a slot. Tensor induction is used only to
intertwine linear maps; the norm estimate then follows from the orthogonal
sum of squared slice norms, not from an estimate on decomposable tensors.
The last section applies this to the grade-wise Schwarz bounds on the
actual logarithmic lowering maps.
-/

noncomputable section
open Module PiTensorProduct OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker TensorGrading

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Coordinates
variable {κ : Type*}

private def coordSlice (i : ι) (p : {j : ι // j ≠ i} → κ) :
    EuclideanSpace ℂ (ι → κ) →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun y := WithLp.toLp 2 fun k ↦ y ((Equiv.piSplitAt i (fun _ : ι ↦ κ)).symm (k, p))
  map_add' _ _ := by apply PiLp.ext; intro k; rfl
  map_smul' _ _ := by apply PiLp.ext; intro k; rfl

private theorem norm_sq_coordSlice [Fintype κ] (i : ι) (y : EuclideanSpace ℂ (ι → κ)) :
    ‖y‖ ^ 2 = ∑ p : {j : ι // j ≠ i} → κ, ‖coordSlice i p y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,
    ← (Equiv.piSplitAt i (fun _ : ι ↦ κ)).symm.sum_comp (fun f ↦ ‖y f‖ ^ 2),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

private theorem coordSlice_hilbertPure (i : ι) (p : {j : ι // j ≠ i} → κ)
    (v : ι → EuclideanSpace ℂ κ) :
    coordSlice i p (hilbertPure v) = (∏ j : {j : ι // j ≠ i}, v j (p j)) • v i := by
  apply PiLp.ext
  intro k
  change (∏ j, v j ((Equiv.piSplitAt i (fun _ : ι ↦ κ)).symm (k, p) j)) =
    (∏ j : {j : ι // j ≠ i}, v j (p j)) * v i k
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_comm]
  simp only [Equiv.piSplitAt_symm_apply]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [dite_eq_right j.property]

end Coordinates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {M : Model V}
  [FiniteDimensional ℂ V] (Q : Flag M)

/-- Read a tensor as a vector in slot `i`, fixing the Hodge indices in the other slots. -/
def hodgeSlice (i : ι) (p : {j : ι // j ≠ i} → Fin (finrank ℂ V)) :
    PiTensorProduct ℂ (fun _ : ι ↦ V) →ₗ[ℂ] V :=
  (hodgeCoords Q).symm.toLinearMap.comp ((coordSlice i p).comp (tensorHodgeCoords Q ι).toLinearMap)

/-- Pythagoras for the slices in a fixed slot of an arbitrary tensor. -/
theorem tensorHodgeNorm_sq_eq_sum_slices (i : ι) (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q x ^ 2 = ∑ p, hodgeNorm Q (hodgeSlice Q i p x) ^ 2 := by
  rw [tensorHodgeNorm, norm_sq_coordSlice i]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← norm_hodgeCoords]
  simp only [hodgeSlice, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

theorem hodgeSlice_tprod (i : ι) (p : {j : ι // j ≠ i} → Fin (finrank ℂ V)) (v : ι → V) :
    hodgeSlice Q i p (tprod ℂ v) =
      (∏ j : {j : ι // j ≠ i}, hodgeCoords Q (v j) (p j)) • v i := by
  apply (hodgeCoords Q).injective
  simp only [hodgeSlice, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    tensorHodgeCoords, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    tensorRealization_tprod, coordSlice_hilbertPure, map_smul]

/-- Slicing intertwines the slot action with the original endomorphism. -/
theorem hodgeSlice_slot (i : ι) (p : {j : ι // j ≠ i} → Fin (finrank ℂ V))
    (θ : Module.End ℂ V) (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    hodgeSlice Q i p (slot i θ x) = θ (hodgeSlice Q i p x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod a v =>
    simp only [map_smul, slot_tprod, hodgeSlice_tprod, Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.property]

/-- A single slot costs at most the original Hodge bound. If all fibre lengths
vanish, the presence of slot `i` forces every tensor to have length zero. -/
theorem tensorHodgeNorm_slot_le (i : ι) (θ : Module.End ℂ V) {C : ℝ}
    (hθ : ∀ v, hodgeNorm Q (θ v) ≤ C * hodgeNorm Q v)
    (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q (slot i θ x) ≤ C * tensorHodgeNorm Q x := by
  by_cases h : ∀ v : V, hodgeNorm Q v = 0
  · have hz (y : PiTensorProduct ℂ (fun _ : ι ↦ V)) : tensorHodgeNorm Q y = 0 := by
      rw [← sq_eq_zero_iff, tensorHodgeNorm_sq_eq_sum_slices Q i]
      simp [h]
    rw [hz, hz, mul_zero]
  obtain ⟨v, hv⟩ := not_forall.mp h
  have hv' : 0 < hodgeNorm Q v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans (hθ v)) hv'
  apply (sq_le_sq₀ (show 0 ≤ tensorHodgeNorm Q (slot i θ x) from norm_nonneg _)
    (mul_nonneg hC (show 0 ≤ tensorHodgeNorm Q x from norm_nonneg _))).mp
  rw [mul_pow, tensorHodgeNorm_sq_eq_sum_slices Q i, tensorHodgeNorm_sq_eq_sum_slices Q i,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [hodgeSlice_slot, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hθ _) 2

/-- The Higgs sum on arbitrary tensors, including the empty tensor power. -/
theorem tensorHodgeNorm_tensorHiggs_le (θ : Module.End ℂ V) {C : ℝ}
    (hθ : ∀ v, hodgeNorm Q (θ v) ≤ C * hodgeNorm Q v)
    (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q (tensorHiggs ι θ x) ≤ (Fintype.card ι : ℝ) * C * tensorHodgeNorm Q x := by
  rw [tensorHiggs_apply, LinearMap.sum_apply, tensorHodgeNorm, map_sum]
  calc
    _ ≤ ∑ i : ι, tensorHodgeNorm Q (slot i θ x) := norm_sum_le _ _
    _ ≤ ∑ _i : ι, C * tensorHodgeNorm Q x :=
      Finset.sum_le_sum fun i _ ↦ tensorHodgeNorm_slot_le Q i θ hθ x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

section Endomorphism
variable {X W : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Transport an algebraic endomorphism to the normed space of its coordinates. -/
def coordEnd (e : X ≃ₗ[ℂ] W) (f : Module.End ℂ X) : W →L[ℂ] W :=
  LinearMap.toContinuousLinearMap (e.conj f)

theorem coordEnd_apply (e : X ≃ₗ[ℂ] W) (f : Module.End ℂ X) (w : W) :
    coordEnd e f w = e (f (e.symm w)) := LinearEquiv.conj_apply_apply e f w

end Endomorphism

/-- The hypothesis is the operator norm in Hodge coordinates, not the given norm of `V`. -/
theorem tensorHodgeNorm_tensorHiggs_le_of_opNorm_le (θ : Module.End ℂ V) {C : ℝ}
    (hθ : ‖coordEnd (hodgeCoords Q) θ‖ ≤ C)
    (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q (tensorHiggs ι θ x) ≤ (Fintype.card ι : ℝ) * C * tensorHodgeNorm Q x := by
  refine tensorHodgeNorm_tensorHiggs_le Q θ (fun v ↦ ?_) x
  have hv := (coordEnd (hodgeCoords Q) θ).le_opNorm (hodgeCoords Q v)
  rw [coordEnd_apply, LinearEquiv.symm_apply_apply, norm_hodgeCoords, norm_hodgeCoords] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg _))

variable (ι)

/-- The induced operator norm bound for the full Hilbert tensor power. -/
theorem opNorm_tensorHiggs_le (θ : Module.End ℂ V) {C : ℝ}
    (hθ : ‖coordEnd (hodgeCoords Q) θ‖ ≤ C) :
    ‖coordEnd (tensorHodgeCoords Q ι) (tensorHiggs ι θ)‖ ≤
      (Fintype.card ι : ℝ) * C := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hθ))
  intro y
  rw [coordEnd_apply]
  have hy := tensorHodgeNorm_tensorHiggs_le_of_opNorm_le Q θ hθ ((tensorHodgeCoords Q ι).symm y)
  rw [tensorHodgeNorm, tensorHodgeNorm, LinearEquiv.apply_symm_apply] at hy
  exact hy

section Lowering
open HodgeAdapter Q478.Twelve.PolarizedDifferential PolyDisc
open OAI.NumberTheory.Transcendence.Analytic

/-- Different labels may lie outside `M.steps`, as happens after lowering. -/
private theorem hodgeNorm_sq_sum_grade {g : ℤ → ℤ} (hg : Function.Injective g)
    (v : ℤ → V) (hv : ∀ p ∈ M.steps, v p ∈ Q.grade (g p)) :
    hodgeNorm Q (∑ p ∈ M.steps, v p) ^ 2 = ∑ p ∈ M.steps, hodgeNorm Q (v p) ^ 2 := by
  let w (p : ℤ) := hodgeCoords Q (v p)
  have hi (p : ℤ) (hp : p ∈ M.steps) :
      inner ℂ (w p) (∑ q ∈ M.steps, w q) = inner ℂ (w p) (w p) := by
    rw [inner_sum]
    refine Finset.sum_eq_single_of_mem p hp fun q hq hqp ↦ ?_
    refine (SatSingular.GramPolar.inner_grade Q (hodgeCoords Q).toLinearMap
      (norm_hodgeCoords Q) (v p) (hv q hq)).trans ?_
    rw [← Q.h_Q' (v p) (hv q hq), Q_on_grade Q _ (hv p hp), ite_eq_right (hg.ne hqp)]
    simp
  simp only [← norm_hodgeCoords, map_sum, @norm_sq_eq_re_inner ℂ, sum_inner]
  exact Finset.sum_congr rfl fun p hp ↦ congrArg _ (hi p hp)

/-- A lowering map with a common bound on the individual grades has that
same bound on the full fibre: the images are in distinct grades. -/
theorem hodgeNorm_le_of_lowering (θ : Module.End ℂ V) {C : ℝ} (hC : 0 ≤ C)
    (hdeg : ∀ p ∈ M.steps, ∀ v ∈ Q.grade p, θ v ∈ Q.grade (p - 1))
    (hθ : ∀ p ∈ M.steps, ∀ v ∈ Q.grade p, hodgeNorm Q (θ v) ≤ C * hodgeNorm Q v)
    (v : V) : hodgeNorm Q (θ v) ≤ C * hodgeNorm Q v := by
  have hout := hodgeNorm_sq_sum_grade Q (g := fun p ↦ p - 1) sub_left_injective
    (fun p ↦ θ (Q.Q p v)) (fun p hp ↦ hdeg p hp _ (Q.Q_mem p v))
  have hin := hodgeNorm_sq_sum_grade Q Function.injective_id
    (fun p ↦ Q.Q p v) (fun p _ ↦ Q.Q_mem p v)
  rw [← map_sum, Q.sum_Q] at hout
  rw [Q.sum_Q] at hin
  apply (sq_le_sq₀ (show 0 ≤ hodgeNorm Q (θ v) from Real.sqrt_nonneg _)
    (mul_nonneg hC (show 0 ≤ hodgeNorm Q v from Real.sqrt_nonneg _))).mp
  rw [mul_pow, hout, hin, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hθ p hp _ (Q.Q_mem p v)) 2

/-- One constant for every log direction, all input grades and every tensor power.
Only the explicit cardinality factor depends on the number of slots. -/
theorem uniform_tensorHiggs_logVector {d : ℕ} {s ρ : ℝ} (M : Model V) (a : Cn d)
    (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset (Fin d)) (F : Cn d → Flag M),
      (∀ z ∈ logBox A ρ, HAt F z) → ∀ z ∈ logSubbox A s, ∀ k,
      ∀ (I : Type*) [Fintype I] [DecidableEq I] (x : PiTensorProduct ℂ (fun _ : I ↦ V)),
        tensorHodgeNorm (F z) (tensorHiggs I (lowering F z (logVector A a z k)) x) ≤
          (Fintype.card I : ℝ) * K * tensorHodgeNorm (F z) x := by
  choose C hC using fun p ↦ uniform_logVector M p a hs hsρ
  obtain ⟨K, hK⟩ := (M.steps.image C).exists_le
  have hk : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 K, hk, ?_⟩
  intro A F hf z hz k I _ _ x
  refine tensorHodgeNorm_tensorHiggs_le (F z) _ (hodgeNorm_le_of_lowering (F z) _ hk.le
    (fun p _ v hv ↦ lowering_degree _ _ _ p v hv) ?_) x
  intro p hp v hv
  exact ((hC p).2 A F hf z hz k v hv).trans (mul_le_mul_of_nonneg_right
    ((hK _ (Finset.mem_image_of_mem C hp)).trans (le_max_right _ _)) (Real.sqrt_nonneg _))

end Lowering

end Positive.Active.Deng.GradeDet
end
