import PMKerGram42

/-! A constant polarization on an indexed tensor power, in any fixed coordinates.
The fibre at one flag provides a positive realization; undo its Weil signs in
one slot of the pairing. The resulting product formula on pure tensors is
independent of that flag. No regularity of a choice of orthonormal bases is used. -/
noncomputable section
open Module Filter Topology PiTensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6500
namespace Positive.Active.Deng.TensorFlag43
open Higgs.Plucker HodgeAdapter TensorGrading GradeDet GraphReadChart
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {M : Model V} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

private def signs (B : Flag M) : Module.End ℂ V :=
  ∑ p ∈ M.steps, (sg p : ℂ) • (B.Q p).toLinearMap

private theorem unsign (B : Flag M) (x y : V) :
    inner ℂ (hodgeCoords B x) (hodgeCoords B (signs B y)) = M.h x y := by
  have he : signs B y = ∑ p ∈ M.steps, (sg p : ℂ) • B.Q p y := by
    simp only [signs, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
  rw [he, map_sum, inner_sum]
  conv_rhs => rw [← B.sum_Q y, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, inner_smul_right]
  have e := SatSingular.GramPolar.inner_grade B (hodgeCoords B).toLinearMap
    (norm_hodgeCoords B) x (B.Q_mem p y)
  simp only [LinearEquiv.coe_coe] at e
  rw [e, ← mul_assoc, ← Complex.ofReal_mul, sg_mul_self, Complex.ofReal_one, one_mul]

private def changeSign (B : Flag M) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (signs B) (by
      have hi : Function.Injective (signs B) := by
        apply (injective_iff_map_eq_zero _).mpr
        intro y hy
        apply M.nondeg y
        intro x
        rw [← unsign B x y, hy, map_zero, inner_zero_right]
      exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)

private theorem pure_inner (B : Flag M) (v w : ι → V) :
    inner ℂ (tensorHodgeCoords B ι (tprod ℂ v)) (tensorHodgeCoords B ι (tprod ℂ w)) =
      ∏ i, inner ℂ (hodgeCoords B (v i)) (hodgeCoords B (w i)) := by
  apply (tensorHodgeCore_inner_tprod B v w).trans
  exact Finset.prod_congr rfl fun i _ ↦ (SatSingular.GramPolar.inner_hodge B
    (hodgeCoords B).toLinearMap (norm_hodgeCoords B) (v i) (w i)).symm

variable (e : (PiTensorProduct ℂ (fun _ : ι ↦ V)) ≃ₗ[ℂ] W) (B : Flag M)

private def signedCoords (B : Flag M) (ι : Type) [Fintype ι] :
    PiTensorProduct ℂ (fun _ : ι ↦ V) ≃ₗ[ℂ] EuclideanSpace ℂ (ι → Fin (finrank ℂ V)) :=
  (PiTensorProduct.congr (fun _ : ι ↦ changeSign B)).trans (tensorHodgeCoords B ι)

private def form : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ where
  toFun x := {
    toFun := fun y ↦ inner ℂ (tensorHodgeCoords B ι (e.symm x)) (signedCoords B ι (e.symm y))
    map_add' := by intros; simp only [map_add, inner_add_right]
    map_smul' := by intros; simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' x y := by ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, inner_add_left, LinearMap.add_apply]
  map_smul' a x := by ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, inner_smul_left, LinearMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℂ W] in
private theorem product (v w : ι → V) :
    form e B (e (tprod ℂ v)) (e (tprod ℂ w)) = ∏ i, M.h (v i) (w i) := by
  change inner ℂ (tensorHodgeCoords B ι (e.symm (e (tprod ℂ v))))
    (signedCoords B ι (e.symm (e (tprod ℂ w)))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, signedCoords, LinearEquiv.trans_apply,
    PiTensorProduct.congr_tprod, pure_inner]
  exact Finset.prod_congr rfl fun i _ ↦ unsign B _ _

omit [FiniteDimensional ℂ W] in
private theorem symmetry : (form e B).IsSymm := by
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul_tprod a v =>
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul_tprod b w =>
      simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul,
        starRingEnd_self_apply, product, map_prod, M.symm.eq]
      ring

/-- The marking here only serves the local flag calculus: it is not used to
construct an arithmetic orbit or an integral variation. -/
def polarized : Model W where
  h := form e B
  symm := symmetry e B
  nondeg := by
    intro y hy
    let v := signedCoords B ι (e.symm y)
    obtain ⟨x, hx⟩ := (tensorHodgeCoords B ι).surjective v
    have h := hy (e x)
    change inner ℂ (tensorHodgeCoords B ι (e.symm (e x))) v = 0 at h
    rw [e.symm_apply_apply, hx] at h
    exact e.symm.map_eq_zero_iff.mp ((signedCoords B ι).map_eq_zero_iff.mp (inner_self_eq_zero.mp h))
  Λ := Set.range (finBasis ℂ W)
  spans := (finBasis ℂ W).span_eq
  closed := (Set.finite_range _).isClosed
  discrete := (Set.finite_range _).isDiscrete
  lo := Fintype.card ι * M.lo
  hi := Fintype.card ι * M.hi
  le := mul_le_mul_of_nonneg_left M.le (Int.natCast_nonneg _)

private theorem sign_prod (w : ι → ℤ) :
    (∏ i, (sg (w i) : ℂ)) = (sg (∑ i, w i) : ℂ) := by
  suffices ∀ s : Finset ι, (∏ i ∈ s, (sg (w i) : ℂ)) = (sg (∑ i ∈ s, w i) : ℂ) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    simp only [sg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), Complex.ofReal_mul]

/-- The second argument can be an arbitrary vector in a total grade:
there is no assumption that it is decomposable or has a fixed multidegree. -/
theorem pair (Q : Flag M) (p : ℤ) (x y : 𝕋) (hy : y ∈ (total ι Q).piece p) :
    inner ℂ (tensorHodgeCoords Q ι x) (tensorHodgeCoords Q ι y) =
      (sg p : ℂ) * (polarized e B).h (e x) (e y) := by
  change y ∈ tensorWeightSpace ι id Q.grade p at hy
  unfold tensorWeightSpace at hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, inner_add_right, hu, hv, mul_add]
  | smul a u _ hu => simp only [map_smul, inner_smul_right, hu, smul_eq_mul]; ring
  | mem z hz =>
    obtain ⟨w, v, hw, hv, rfl⟩ := hz
    change (∑ i, w i) = p at hw
    induction x using PiTensorProduct.induction_on with
    | add u v hu hv => simp only [map_add, inner_add_left, hu, hv, LinearMap.add_apply, mul_add]
    | smul_tprod a u =>
      have hx (i : ι) : inner ℂ (hodgeCoords Q (u i)) (hodgeCoords Q (v i)) =
          (sg (w i) : ℂ) * M.h (u i) (v i) :=
        SatSingular.GramPolar.inner_grade Q (hodgeCoords Q).toLinearMap (norm_hodgeCoords Q) (u i) (hv i)
      have ht : (polarized e B).h (e (tprod ℂ u)) (e (tprod ℂ v)) = ∏ i, M.h (u i) (v i) := product e B _ _
      simp only [map_smul, inner_smul_left, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, ht, pure_inner, hx, Finset.prod_mul_distrib, sign_prod, hw]
      ring
end Positive.Active.Deng.TensorFlag43
end
