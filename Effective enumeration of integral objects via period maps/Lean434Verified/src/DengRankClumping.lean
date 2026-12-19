import DengRankArbitrary

noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
namespace Higgs.Plucker.RankClumping
open Unipotent GeneralSNC RankDisk RankCross RankMixed Transverse BaseGauge
attribute [local instance] charsFintype

/-! # Arbitrary simultaneous phases

No power of the semisimple part is assumed to be scalar. The integer
modification and its error are kept separate, including in descent. -/

/-- A single return time for a finite list of rotations. The strict upper
bound on each *integer* order is important for descent. -/
theorem simultaneous {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Ico (0:ℝ) 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∃ b : ι → ℕ, ∀ i, b i < D ∧ |D * w i - b i| < η := by
  let a (m : ℕ) (i : ι) := ⌊(m:ℝ) * w i⌋₊
  let x (m : ℕ) (i : ι) : ℝ := (m:ℝ) * w i - a m i
  have hx (m : ℕ) : x m ∈ Set.Icc (0 : ι → ℝ) (fun _ ↦ 1) := by
    constructor
    · intro i; exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i).1))
    · intro i; exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  obtain ⟨u,_,φ,hφ,hu⟩ := isCompact_Icc.tendsto_subseq hx
  have he := Metric.tendsto_nhds.mp hu _ (half_pos hη)
  obtain ⟨l,hl⟩ := he.exists
  have hg : ∀ᶠ m in atTop, ∀ i, (φ l : ℝ) + 1 < (φ m : ℝ) * (1 - w i) := by
    apply eventually_all.mpr; intro i
    exact ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const
      (sub_pos.mpr (hw i).2)).eventually (eventually_gt_atTop _)
  obtain ⟨m,hm,hg',hlm⟩ := (he.and (hg.and (eventually_gt_atTop l))).exists
  have hlt := hφ hlm
  refine ⟨φ m - φ l,Nat.sub_pos_of_lt hlt,fun i ↦ a (φ m) i - a (φ l) i,fun i ↦ ?_⟩
  have hle : a (φ l) i ≤ a (φ m) i := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hlt.le) (hw i).1)
  have hd : dist (x (φ m) i) (x (φ l) i) < η := by
    apply (dist_le_pi_dist (x (φ m)) (x (φ l)) i).trans_lt
    refine (dist_triangle_right _ _ u).trans_lt ?_
    exact (add_lt_add hm hl).trans_eq (add_halves η)
  rw [Real.dist_eq] at hd
  constructor
  · have ha : (a (φ m) i : ℝ) ≤ (φ m:ℝ) * w i := Nat.floor_le
      (mul_nonneg (Nat.cast_nonneg _) (hw i).1)
    have h : (a (φ m) i : ℝ) < (φ m:ℝ) - φ l := by linarith only [ha,hg' i]
    rw [← Nat.cast_sub hlt.le] at h
    exact (Nat.sub_le _ _).trans_lt (Nat.cast_lt.mp h)
  · rw [Nat.cast_sub hlt.le,Nat.cast_sub hle]
    convert hd using 2
    unfold x; ring

variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] {T : Fin n → Module.End ℂ B} {A : Finset (Fin n)}
  {i : Fin n} {ρ : ℝ} {D : ℕ}

structure Orders (T : Fin n → Module.End ℂ B) (A : Finset (Fin n)) (D : ℕ) where
  pos : 0 < D
  ord : Character T → Fin n → ℕ
  small : ∀ χ, ∀ j ∈ A, ord χ j < D

theorem orders_exist (T : Fin n → Module.End ℂ B) (A : Finset (Fin n)) {η : ℝ} (hη : 0 < η) :
    ∃ D, ∃ c : Orders T A D, ∀ χ j, |D * weight (χ.val j) - c.ord χ j| < η := by
  obtain ⟨D,hD,b,hb⟩ := simultaneous (fun z : Character T × Fin n ↦ weight (z.1.val z.2))
    (fun _ ↦ weight_range _) hη
  exact ⟨D,⟨hD,fun χ j ↦ b (χ,j),fun χ j _ ↦ (hb (χ,j)).1⟩,fun χ j ↦ (hb (χ,j)).2⟩

variable (hc : ∀ j l, Commute (T j) (T l)) (hu : ∀ χ : Character T, ∀ j, ‖χ.val j‖ = 1)
  (c : Orders T A D)

def diagonal (y : Cn n) : B →ₗ[ℂ] B :=
  (assemble hc).toLinearMap.comp (LinearMap.pi (fun χ ↦
    monoFactor A (c.ord χ) y • (component hc χ).toLinearMap))

theorem component_diagonal (χ : Character T) (y : Cn n) (v : B) :
    component hc χ (diagonal hc c y v) = monoFactor A (c.ord χ) y • component hc χ v := by
  change (assemble hc).symm (assemble hc _) χ = _
  rw [LinearEquiv.symm_apply_apply]; rfl

theorem diagonal_injective {y : Cn n} (hy : y ∈ sncBox A ρ) :
    Function.Injective (diagonal hc c y) := by
  intro v w he
  apply (assemble hc).symm.injective
  funext χ
  have e := congrArg (component hc χ) he
  rw [component_diagonal,component_diagonal] at e
  exact smul_right_injective _ (show monoFactor A (c.ord χ) y ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ ((hy j).2 hj)) e

theorem diagonal_analytic {y : Cn n} {v : Cn n → B} (hv : AnalyticAt ℂ v y) :
    AnalyticAt ℂ (fun t ↦ diagonal hc c t (v t)) y := by
  refine ((assemble hc).toLinearMap.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_pi_iff.mpr fun χ ↦ ?_)
  have h : AnalyticAt ℂ (monoFactor A (c.ord χ)) y := by
    unfold monoFactor
    exact Finset.analyticAt_fun_prod _ fun j _ ↦ (analyticAt_pi_iff.mp analyticAt_id j).fun_pow _
  exact h.fun_smul (((component hc χ).analyticAt _).comp hv)

/-- The upstairs family is a holomorphic modification of the original one
on the punctured locus, even when none of the projections preserves a step. -/
def upstairs (E : Cn n → Submodule ℂ B) (y : Cn n) : Submodule ℂ B :=
  (E (cover A D y)).map (diagonal hc c y)

theorem upstairs_columns {E : Cn n → Submodule ℂ B} {d : ℕ} {y : Cn n}
    (hy : y ∈ sncBox A ρ) (he : HasColumns E d (cover A D y)) :
    HasColumns (upstairs hc c E) d y := by
  obtain ⟨v,hi,ha⟩ := he
  refine ⟨fun j w ↦ diagonal hc c w (v j (cover A D w)),
    hi.map' _ (LinearMap.ker_eq_bot.mpr (diagonal_injective hc c hy)),fun j ↦ ?_⟩
  have h := cover_analytic A D y
  refine ⟨diagonal_analytic hc c ((ha j).1.comp h),?_⟩
  filter_upwards [h.continuousAt.eventually (ha j).2] with w hw
  exact ⟨_,hw,rfl⟩

section Descent

open private root cover_root root_tendsto exponent exponent_lt from DengRankMixed

omit [FiniteDimensional ℂ B] in
private theorem factor_lower (χ : Character T) {y : Cn n} (hy : y ∈ sncBox A (min 1 ρ)) :
    ‖∏ j ∈ A, cover A D y j‖ ^ exponent D ≤ ‖monoFactor A (c.ord χ) y‖ := by
  have h : ‖∏ j ∈ A, cover A D y j‖ = (∏ j ∈ A, ‖y j‖) ^ D := by
    rw [norm_prod,← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [cover,ite_eq_left hj,norm_pow]
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast c.pos.ne'
  rw [h,← Real.rpow_natCast_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),exponent,
    mul_div_cancel₀ _ hD,Real.rpow_natCast,← Finset.prod_pow,monoFactor,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) ((lt_min_iff.mp (hy j).1).1.le)
    (Nat.le_sub_one_of_lt (c.small χ j hj))

private theorem diagonal_lower {y : Cn n} (hy : y ∈ sncBox A (min 1 ρ)) (v : B) :
    ‖∏ j ∈ A, cover A D y j‖ ^ exponent D * ‖v‖ ≤
      (∑ χ, ‖component hc χ‖) * ‖diagonal hc c y v‖ := by
  have h : ‖v‖ ≤ ∑ χ : Character T, ‖(component hc χ v : B)‖ :=
    (congrArg norm (sum_components hc v).symm).le.trans (norm_sum_le _ _)
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  rw [Submodule.norm_coe]
  refine (mul_le_mul_of_nonneg_right (factor_lower c χ hy) (norm_nonneg _)).trans ?_
  rw [← norm_smul,← component_diagonal hc]
  exact (component hc χ).le_opNorm _

private theorem diagonal_rows (x : B) (hx : x ≠ 0) :
    ∃ (L : B →ₗ[ℂ] ℂ) (b : Fin n → ℕ), (∀ y v, L (diagonal hc c y v) = monoFactor A b y * L v) ∧
      L x ≠ 0 := by
  have hχ : ∃ χ, component hc χ x ≠ 0 := by
    by_contra! hall
    exact hx (by simpa [hall] using (sum_components hc x).symm)
  obtain ⟨χ,hχ⟩ := hχ
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hχ)
  refine ⟨f.toLinearMap.comp (component hc χ).toLinearMap,c.ord χ,?_,?_⟩
  · intro y v
    change f (component hc χ _) = _ * f (component hc χ _)
    rw [component_diagonal,map_smul,smul_eq_mul]
  · change f (component hc χ x) ≠ 0
    rw [hf]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hχ)

/-- Descent does not require a split limiting flag. Choose homogeneous rows
*after* taking the upstairs limit. The largest possible pole downstairs has
order `(D-1)/D`, so the subpole theorem applies on the original box. -/
theorem descend_limit {d : ℕ} {E : Cn n → Submodule ℂ B} (hρ : 0 < ρ)
    (he : ∀ t ∈ sncBox A ρ, HasColumns E d t)
    (hd : finrank ℂ (limitSpan (𝓝[sncBox A (min 1 ρ)] (0 : Cn n)) (upstairs hc c E)) ≤ d) :
    finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) E) = d := by
  obtain ⟨a,b,ha,hi⟩ := exists_separating_rows
    (fun (L : B →ₗ[ℂ] ℂ) (b : Fin n → ℕ) ↦ ∀ y v,
      L (diagonal hc c y v) = monoFactor A b y * L v)
    (by simp) (diagonal_rows hc c) _ hd
  obtain ⟨C,hC,hb⟩ := uniform_inverse _ hi
  let J := ∑ χ, ‖component hc χ‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun χ _ ↦ norm_nonneg (component hc χ)
  refine finrank_limitSpan_of_subpole (C := J * C) hρ (readout a d)
    (by filter_upwards [self_mem_nhdsWithin] with t ht using he t ht) (exponent_lt c.pos) ?_
  have ht := root_tendsto A c.pos hρ
  filter_upwards [self_mem_nhdsWithin,ht.eventually self_mem_nhdsWithin,ht.eventually hb]
    with t ht hy hL v hv
  let y := root A D t
  have e : cover A D y = t := cover_root c.pos ht
  have h₁ : ‖readout a d (diagonal hc c y v)‖ ≤ ‖readout a d v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    change ‖a j.val (diagonal hc c y v)‖ ≤ _
    rw [ha,norm_mul]
    have h : ‖monoFactor A (b j.val) y‖ ≤ 1 := by
      rw [monoFactor,norm_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (lt_min_iff.mp (hy j).1).1.le
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_le_pi_norm (readout a d v) j)
  have h₂ := hL (diagonal hc c y v) ⟨v,by rw [e]; exact hv,rfl⟩
  have h₃ := diagonal_lower hc c hy v
  rw [e] at h₃
  have hp : 0 < ‖∏ j ∈ A, t j‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr
    (fun j hj ↦ (ht j).2 hj))
  rw [Real.rpow_neg hp.le, mul_comm (J*C),mul_assoc,le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp _)]
  rw [mul_assoc J]
  exact h₃.trans (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁ hC.le)) hJ)
end Descent


#print axioms orders_exist
#print axioms descend_limit

/-! Quantitative tools at a moving centre. The mirror of HiggsPluckerFrame
predates its maximal-minor estimates, so the finite row argument below is
kept private to this file. -/
section Rows
open private minor_update from HiggsPluckerFrame
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {m n : ℕ}

/-- Maximize over ordered minors, including in rank zero. The selected
columns are distinct, and every normalized minor has norm at most one. -/
private theorem exists_maximal_minor (b : Basis (Fin m) ℂ V) {v : Fin n → V}
    (hv : LinearIndependent ℂ v) :
    ∃ a : Fin n → Fin m, Function.Injective a ∧ minor b v a ≠ 0 ∧
      ∀ k, ‖minor b v k / minor b v a‖ ≤ 1 := by
  obtain ⟨j,hj⟩ := exists_minor b hv
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun k ↦ ‖minor b v k‖)
    ⟨j,Finset.mem_univ _⟩
  have hp := (norm_pos_iff.mpr hj).trans_le (ha j (Finset.mem_univ _))
  have hn := norm_pos_iff.mp hp
  refine ⟨a,?_,hn,fun k ↦ ?_⟩
  · intro i l he
    by_contra h
    apply hn
    unfold minor
    exact Matrix.det_zero_of_column_eq h fun r ↦ by simp only [Matrix.of_apply,he]
  · rw [norm_div,div_le_one hp]
    exact ha k (Finset.mem_univ _)

/-- Reconstruction on the entire row space, from only the single exchanges.
This also applies to the image under an overcomplete list of observations. -/
private theorem coord_eq_sum_exchanges (b : Basis (Fin m) ℂ V) {v : Fin n → V}
    {a : Fin n → Fin m} (ha : minor b v a ≠ 0) {w : V}
    (hw : w ∈ Submodule.span ℂ (Set.range v)) (k : Fin m) :
    b.coord k w = ∑ i, (minor b v (Function.update a i k) / minor b v a) * b.coord (a i) w := by
  let A := Matrix.of fun l j ↦ b.coord (a j) (v l)
  let d := fun l ↦ b.coord k (v l)
  let r := fun i ↦ minor b v (Function.update a i k) / minor b v a
  let f : V →ₗ[ℂ] ℂ := b.coord k - ∑ i, r i • b.coord (a i)
  have hs : Submodule.span ℂ (Set.range v) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change f (v l) = 0
    simp only [f,LinearMap.sub_apply,sub_eq_zero,LinearMap.sum_apply]
    change d l = ∑ i, r i * b.coord (a i) (v l)
    simp only [r,minor_update,div_mul_eq_mul_div,← Finset.sum_div]
    change d l = (∑ i, A.cramer d i * A l i) / A.det
    simp_rw [mul_comm (A.cramer d _) _]
    have hA : A.det ≠ 0 := ha
    rw [← Matrix.mulVec_apply_eq_sum,Matrix.mulVec_cramer,Pi.smul_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ hA]
  have hz := LinearMap.mem_ker.mp (hs hw)
  simp only [f,LinearMap.sub_apply,sub_eq_zero,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,r] at hz
  exact hz

/-- A quantitative inverse in the supremum norm of the ambient coordinates.
The loss is the rank times the exchange bound, not the number of ambient rows. -/
private theorem norm_le_pivot_of_exchanges (b : Basis (Fin m) ℂ V) {v : Fin n → V}
    {a : Fin n → Fin m} (ha : minor b v a ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i k, ‖minor b v (Function.update a i k) / minor b v a‖ ≤ C)
    {w : V} (hw : w ∈ Submodule.span ℂ (Set.range v)) :
    ‖b.equivFun w‖ ≤ (n : ℝ) * (C * ‖fun i ↦ b.coord (a i) w‖) := by
  let t := fun i ↦ b.coord (a i) w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  change ‖b.coord k w‖ ≤ (n : ℝ) * (C * ‖t‖)
  rw [coord_eq_sum_exchanges b ha hw k]
  apply (norm_sum_le _ _).trans
  have hcard : (Finset.univ : Finset (Fin n)).card • (C * ‖t‖) = (n : ℝ) * (C * ‖t‖) := by
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ ?_) hcard.le
  intro i _
  rw [norm_mul]
  exact mul_le_mul (hc i k) (norm_le_pi_norm t i) (norm_nonneg _) hC

/-- One-sided stability. Only the vector being tested needs a nearby vector
in the centre space. In particular there is no continuity hypothesis on a
choice of frames for the perturbed subspaces. -/
private theorem norm_le_pivot_of_close {a : Fin n → Fin m} {x y : Fin m → ℂ}
    (hy : ‖y‖ ≤ (n : ℝ) * ‖y ∘ a‖)
    (hxy : 2 * ((n : ℝ) + 1) * ‖x - y‖ ≤ ‖x‖) :
    ‖x‖ ≤ 2 * (n : ℝ) * ‖x ∘ a‖ := by
  have hd : ‖x ∘ a - y ∘ a‖ ≤ ‖x - y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact norm_le_pi_norm (x - y) (a i)
  have hp := (norm_le_norm_add_norm_sub (x ∘ a) (y ∘ a)).trans
    (add_le_add le_rfl hd)
  have ht := hy.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))
  linarith only [hxy,ht,norm_le_norm_add_norm_sub' x y]

/-- A fixed, possibly redundant, injective family of observations supplies
exactly the rank many distinct rows. The relative tolerance depends only on
the rank. No limit of subspaces, block invariance, or choice of a local basis
for the perturbation is an input. -/
private theorem exists_stable_pivot (R : V →ₗ[ℂ] (Fin m → ℂ)) (hR : Function.Injective R)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    ∃ a : Fin (finrank ℂ U) → Fin m, Function.Injective a ∧
      (∀ y ∈ U, ‖R y‖ ≤ (finrank ℂ U : ℝ) * ‖R y ∘ a‖) ∧
      ∀ x : V, (∃ y ∈ U, 2 * ((finrank ℂ U : ℝ) + 1) * ‖R x - R y‖ ≤ ‖R x‖) →
        ‖R x‖ ≤ 2 * (finrank ℂ U : ℝ) * ‖R x ∘ a‖ := by
  let f := R.comp U.subtype
  let e := finBasis ℂ U
  let b := Pi.basisFun ℂ (Fin m)
  have hf : Function.Injective f := hR.comp U.subtype_injective
  obtain ⟨a,hi,ha,hc⟩ := exists_maximal_minor b (e.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr hf))
  have h (y : V) (hy : y ∈ U) : ‖R y‖ ≤ (finrank ℂ U : ℝ) * ‖R y ∘ a‖ := by
    have hw : R y ∈ Submodule.span ℂ (Set.range (f ∘ e)) := by
      rw [Set.range_comp,← Submodule.map_span,e.span_eq]
      exact ⟨⟨y,hy⟩,Submodule.mem_top,rfl⟩
    have hbound := norm_le_pivot_of_exchanges b ha zero_le_one (fun i k ↦ hc _) hw
    simpa only [b,Pi.basisFun_equivFun,LinearEquiv.refl_apply,Basis.coord_apply,
      Pi.basisFun_repr,one_mul,Function.comp_def] using hbound
  refine ⟨a,hi,h,?_⟩
  rintro x ⟨y,hy,hxy⟩
  exact norm_le_pivot_of_close (h y hy) hxy

end Rows

open private lag reconstruct mesh push_horizontal expansion from DengRankDisk
section Sampling
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
private theorem tuned_samples (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : ℂ) (c : ℕ → W) (P : ℂ → W),
      (∀ u, P u = ∑ i ∈ Finset.range d, (a+b*u)^i • c i) →
      (∀ j : ℕ, j ≤ d → ‖P j‖ ≤ 2 * ‖P 0‖) →
      ∀ u, ‖u‖ ≤ δ → ‖P u - P 0‖ ≤ ε * ‖P 0‖ := by
  let S (u : ℂ) := ∑ j ∈ Finset.range (d+1), ‖(lag d j).eval u - (lag d j).eval 0‖
  have hc : Continuous S := continuous_finsetSum _ fun j _ ↦
    ((lag d j).continuous.sub continuous_const).norm
  have hs : ∀ᶠ u in 𝓝 (0 : ℂ), S u < ε/2 := hc.continuousAt.eventually
    (gt_mem_nhds (by simpa [S] using half_pos hε : S 0 < ε/2))
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨δ,hδ,fun a b c P hp hb u hu ↦ ?_⟩
  have recP (z : ℂ) : ∑ j ∈ Finset.range (d+1), (lag d j).eval z • P j = P z := by
    simp_rw [hp]; exact reconstruct a b c z
  have e : P u - P 0 = ∑ j ∈ Finset.range (d+1),
      ((lag d j).eval u - (lag d j).eval 0) • P j := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, recP]
  have hs' : S u < ε/2 := h (by simpa using hu : u ∈ closedBall (0 : ℂ) δ)
  rw [e]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ S u * (2 * ‖P 0‖) := by
      unfold S; rw [Finset.sum_mul]; apply Finset.sum_le_sum
      intro j hj; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (norm_nonneg _)
    _ ≤ ε * ‖P 0‖ := by nlinarith [mul_le_mul_of_nonneg_right hs'.le (norm_nonneg (P 0))]
end Sampling

section Window
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}

private theorem mesh (d : ℕ) {η l₀ : ℝ} (hη : 0 < η) (hl : 0 < l₀) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ R ≥ R₀, ∃ N : ℕ,
      0 < ‖(N : ℂ) * Unipotent.turn‖ ∧ R*δ ≤ l₀ * ‖(N : ℂ) * Unipotent.turn‖ ∧
      ∀ j : ℕ, j ≤ d → ‖(N : ℂ) * Unipotent.turn * j‖ ≤ R*η := by
  have ht := norm_pos_iff.mpr turn_ne
  let D := (d+1 : ℝ) * ‖Unipotent.turn‖
  have hd : 0 < D := by unfold D; positivity
  refine ⟨η / D / 2 * (l₀ * ‖Unipotent.turn‖),2 * D / η,by positivity,by positivity,?_⟩
  intro R hR
  have ha : 2 ≤ R * η / D := (le_div_iff₀ hd).mpr ((div_le_iff₀ hη).mp hR)
  let N := ⌊R * η / D⌋₊
  have hlo : R * η / D / 2 ≤ N := by
    have hn : R * η / D < ↑N + 1 := Nat.lt_floor_add_one _
    linarith
  have hhi : (N : ℝ) * D ≤ R * η := (le_div_iff₀ hd).mp (Nat.floor_le (by linarith))
  have hn : 0 < (N : ℝ) := by linarith
  refine ⟨N,?_,?_,?_⟩
  · rw [norm_mul, Complex.norm_natCast]; positivity
  · rw [norm_mul, Complex.norm_natCast]
    convert mul_le_mul_of_nonneg_right hlo (mul_pos hl ht).le using 1 <;> ring
  · intro j hj
    rw [norm_mul,norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hj' : (j : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hj
    exact (mul_le_mul_of_nonneg_left hj' (mul_pos hn ht).le).trans (by
      unfold D at hhi; linarith)

/-- From a horizontal half-plane and scalar deck periodicity of the length
of a polynomial vector, bound its *vector* variation in the fixed Hodge norm.
The constants depend only on the model and the degree cutoff. -/
private theorem tuned_window (M : Model V) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ (c : ℝ) (F : ℂ → Flag M),
      (∀ z : ℂ, c < z.re → HAt F z) → ∀ (g : ℂ → V) (v : ℕ → V),
      (∀ z, g z = ∑ i ∈ Finset.range d, (z/Unipotent.turn)^i • v i) →
      (∀ z : ℂ, c < z.re → hodgeNorm (F (z+Unipotent.turn)) (g (z+Unipotent.turn)) = hodgeNorm (F z) (g z)) →
      ∀ x : ℂ, R₀ ≤ (x.re-c)/2 → ∀ w, dist w x ≤ (x.re-c)/2 * δ →
        hodgeNorm (F x) (g w - g x) ≤ ε * hodgeNorm (F x) (g x) := by
  obtain ⟨η,hη,hs⟩ := uniform_hodge_radius M
  obtain ⟨l,hl,hp⟩ := tuned_samples (W := EuclideanSpace ℂ (Fin (finrank ℂ V))) d hε
  obtain ⟨δ,R₀,hδ,hR₀,hm⟩ := mesh d hη hl
  refine ⟨δ,R₀,hδ,hR₀,?_⟩
  intro c F hf g v hg hd x hx w hw
  let R := (x.re-c)/2
  have hx' : c < x.re := by linarith
  have hf' (y : ℂ) (hy : dist y x ≤ R) : HAt F y := by
    apply hf
    rw [dist_eq_norm] at hy
    have h := (neg_le_abs (y-x).re).trans ((Complex.abs_re_le_norm _).trans hy)
    rw [Complex.sub_re] at h; unfold R at h; linarith
  have deck (m : ℕ) : hodgeNorm (F (x + m • Unipotent.turn)) (g (x + m • Unipotent.turn)) =
      hodgeNorm (F x) (g x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul,← add_assoc,hd _ (by simpa using hx'),ih]
  obtain ⟨N,hn,hw',hj⟩ := hm R hx
  let t := (N : ℂ) * Unipotent.turn
  obtain ⟨e,he⟩ := exists_hodge_coordinates (F x) rfl
  let P := fun u : ℂ ↦ e (g (x+t*u))
  have h0 : P 0 = e (g x) := by simp [P]
  have rep (u : ℂ) : P u = ∑ i ∈ Finset.range d, (x/Unipotent.turn + t/Unipotent.turn*u)^i • e (v i) := by
    unfold P; rw [hg, map_sum, show (x+t*u)/Unipotent.turn = x/Unipotent.turn + t/Unipotent.turn*u by ring]
    simp only [map_smul]
  have hb (j : ℕ) (h : j ≤ d) : ‖P j‖ ≤ 2 * ‖P 0‖ := by
    let y := x + t*j
    have hy : dist y x ≤ R*η := by rw [dist_eq_norm,show y-x = t*j by unfold y; abel]; exact hj j h
    have hk := (hs F x R hf' y hy (g y)).2
    have hy' : y = x + (N*j) • Unipotent.turn := by
      simp only [y,t,nsmul_eq_mul,Nat.cast_mul]; ring
    have hdeck : hodgeNorm (F y) (g y) = hodgeNorm (F x) (g x) := hy' ▸ deck (N*j)
    rw [h0,show P j = e (g y) from rfl, he,he,← hdeck]
    have hs1 := hodgeNorm_sq (F x) (g y)
    have hs2 := hodgeNorm_sq (F y) (g y)
    have hn' : 0 ≤ hodgeNorm (F y) (g y) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (hodgeNorm (F y) (g y))]
  have hu : ‖(w-x)/t‖ ≤ l := by
    rw [norm_div,← dist_eq_norm]; exact (div_le_iff₀ hn).mpr (hw.trans hw')
  have H := hp _ _ _ P rep hb _ hu
  have hw'' : x + t*((w-x)/t) = w := by
    rw [mul_div_cancel₀ _ (norm_pos_iff.mp hn : t ≠ 0)]; abel
  rw [h0, show P ((w-x)/t) = e (g w) by unfold P; rw [hw''], ← map_sub, he, he] at H
  exact H
end Window

section Projection
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}
private theorem tuned_tube (A : Flag M) (p : ℤ) {ε : ℝ} (hε : 0 < ε) :
    {B : Flag M | ∀ v, hodgeNorm A (B.P p v - A.P p v) ≤ ε * hodgeNorm A v} ∈ 𝓝 A := by
  obtain ⟨e,he⟩ := exists_hodge_coordinates A rfl
  let a := e.toContinuousLinearEquiv.toContinuousLinearMap
  let b := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fun B : Flag M ↦ a.comp (((B.P p) - (A.P p)).comp b)
  have hc : Continuous L := by
    have hh := Flag.continuous_P (M := M) p
    unfold L; fun_prop
  have hl : ∀ᶠ B in 𝓝 A, ‖L B‖ < ε := hc.norm.continuousAt.eventually
    (gt_mem_nhds (by simpa [L] using hε : ‖L A‖ < ε))
  filter_upwards [hl] with B hB v
  have h := ((L B).le_opNorm (e v)).trans (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _))
  change ‖e (B.P p (e.symm (e v)) - A.P p (e.symm (e v)))‖ ≤ _ at h
  rw [LinearEquiv.symm_apply_apply,he,he] at h
  exact h

/-- Schwarz radius for motion of the filtration in the centre metric. -/
private theorem tuned_projection (M : Model V) (p : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ),
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeNorm (F x) ((F y).P p v - (F x).P p v) ≤ ε * hodgeNorm (F x) v := by
  let shape (A : Flag M) : ↥M.steps → Fin (finrank ℂ V + 1) := fun i ↦
    ⟨finrank ℂ (A.grade i), Nat.lt_succ_of_le (A.grade i).finrank_le⟩
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k : Set.range shape,
      ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ), shape (F x) = k.val →
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeNorm (F x) ((F y).P p v - (F x).P p v) ≤ ε * hodgeNorm (F x) v := by
    apply eventually_all.mpr
    rintro ⟨_,A,rfl⟩
    obtain ⟨d,hd,h⟩ := Flag.radius ℂ (tuned_tube A p hε)
    refine (nhdsGT_basis 0).eventually_iff.mpr ⟨d,hd,?_⟩
    intro δ hδ F x R hx hf y hy v
    have hr : 0 ≤ R := nonneg_of_mul_nonneg_left ((dist_nonneg).trans hy) hδ.1
    obtain ⟨e,iso,he⟩ := exists_carries_isometry (A := F x) (B := A)
      (fun i hi ↦ congrArg Fin.val (congrFun hx ⟨i,hi⟩))
    let g := FlagIsometry.push e iso
    have hg (B : Flag M) : Carries e B (g B) := FlagIsometry.mem_push e iso B
    have heq : g (F x) = A := by
      apply MumfordTate.H.VHS.Flag.ext
      ext i w
      obtain ⟨u,rfl⟩ := e.surjective w
      rw [hg (F x) i u, he i u]
    have hh := h (g ∘ F) x R heq (fun z hz ↦ (push_horizontal e iso (hf z hz)).lineAt) y
      (hy.trans (mul_le_mul_of_nonneg_left hδ.2.le hr)) (e v)
    rw [Function.comp_apply,(hg (F y)).projection iso,he.projection iso,← map_sub,
      hodgeNorm, hodgeNorm, he.hodgeSq_eq iso, he.hodgeSq_eq iso] at hh
    exact hh
  obtain ⟨δ,hδ,h⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin) hc).exists
  exact ⟨δ,hδ,fun F x R ↦ h ⟨_,F x,rfl⟩ F x R rfl⟩

end Projection

section Slice
variable {M : Model B} {q : Cn n → Flag M}
local instance (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Algebra ℚ (Module.End ℂ W) := Algebra.compHom _ (algebraMap ℚ ℂ)

/-- The same arbitrarily small relative error for every primary block.
Both radii are measured downstairs, before choosing a cover degree. -/
theorem slice_window (hi : i ∈ A) (p : ℤ) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ z ∈ logBox A ρ, HAt q z)
    (hd : ∀ z ∈ logBox A ρ, ∀ v, hodgeNorm (q (step i z)) (T i v) = hodgeNorm (q z) v) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ x ∈ logBox A ρ,
      R₀ ≤ ((x i).re - -Real.log ρ)/2 → ∀ w : ℂ,
      dist w (x i) ≤ ((x i).re - -Real.log ρ)/2 * δ →
      let z := Function.update x i w
      (∀ v, hodgeNorm (q x) ((q z).P p v - (q x).P p v) ≤ ε * hodgeNorm (q x) v) ∧
      ∀ χ : Character T, ∀ u : B,
        hodgeNorm (q x) (component hc χ (polynomialPart hc hu A z u - polynomialPart hc hu A x u) : B)
        ≤ ε * hodgeNorm (q x) (component hc χ (polynomialPart hc hu A x u) : B) := by
  choose δ R hδ hR hw using fun χ : Character T ↦
    tuned_window M (nilpotencyClass (monodromyLog (unip hc χ i))) hε
  obtain ⟨b,hb,hp⟩ := tuned_projection M p hε
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ χ, d ≤ δ χ := eventually_all.mpr fun χ ↦
    (eventually_lt_nhds (hδ χ)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le
  obtain ⟨d,hd₀,hle⟩ := (Eventually.and (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin) hsmall).exists
  obtain ⟨r₀,hr⟩ := Finite.bddAbove_range R
  refine ⟨min d b,max 1 r₀,lt_min hd₀ hb,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro x hx hR₀ w hdist
  let t (v : ℂ) := Function.update x i v
  let F := q ∘ t
  have hx' : t (x i) = x := Function.update_eq_self i x
  have ht (v : ℂ) (h : -Real.log ρ < v.re) : t v ∈ logBox A ρ := by
    intro j; by_cases hj : j = i
    · subst j; simpa [t,logDomain,hi] using h
    · unfold t; rw [Function.update_of_ne hj]; exact hx j
  have ht' (v : ℂ) : AnalyticAt ℂ t v := by
    apply analyticAt_pi_iff.mpr
    intro j; by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact analyticAt_id
    · simp only [Function.update_of_ne hj]; exact analyticAt_const
  have he (v : ℂ) : t (v+Unipotent.turn) = step i (t v) := by
    funext j; by_cases hj : j = i
    · subst j; simp [t]
    · simp [t,Function.update_of_ne hj,step_other hj]
  have hF (v : ℂ) (hv : -Real.log ρ < v.re) : HAt F v := (hf _ (ht v hv)).comp (ht' v)
  have hpos := one_pos.trans_le ((le_max_left _ _).trans hR₀)
  have hball (v : ℂ) (hv : dist v (x i) ≤ ((x i).re - -Real.log ρ)/2) : HAt F v := by
    apply hF; rw [dist_eq_norm] at hv
    have hh := (neg_le_abs (v-x i).re).trans ((Complex.abs_re_le_norm _).trans hv)
    rw [Complex.sub_re] at hh; linarith only [hh,hpos]
  constructor
  · have hb' := hp F (x i) _ hball w (hdist.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le))
    simp only [F,Function.comp_apply,hx'] at hb'; exact hb'
  intro χ u
  obtain ⟨v,hg⟩ := gauge_slice (fun j ↦ unip_nil hc χ j (char_ne hu χ j))
    (unip_commute hc χ) hi x (component hc χ u)
  obtain ⟨a,ha⟩ := expansion hc hu χ i v
  have hs (z : ℂ) (hz : -Real.log ρ < z.re) :
      hodgeNorm (F (z+Unipotent.turn)) (RankDisk.twist hc hu χ i (z+Unipotent.turn) v : B) =
        hodgeNorm (F z) (RankDisk.twist hc hu χ i z v : B) := by
    rw [RankDisk.twist,correct_turn]
    change hodgeNorm (q (t (z+Unipotent.turn))) ((χ.val i)⁻¹ • T i (RankDisk.twist hc hu χ i z v : B)) = _
    rw [he,hodgeNorm_complex,norm_inv,hu χ i,inv_one,one_mul,hd _ (ht z hz)]; rfl
  have hw' := hw χ _ F hF _ a ha hs (x i)
    ((hr (Set.mem_range_self χ)).trans ((le_max_right _ _).trans hR₀)) w
    (hdist.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hle χ)) hpos.le))
  have hcenter := hg (x i)
  rw [Function.update_eq_self] at hcenter
  simp only [F,Function.comp_apply,hx'] at hw'
  rw [map_sub,component_part,component_part,hg,hcenter]
  exact hw'
end Slice

#print axioms slice_window

section Readout
variable {M : Model B}

/-- Uniformly conditioned, *homogeneous* observations. The chosen rows may
change with the centre, but are fixed across the whole sampling window. -/
private theorem observations (M : Model B) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q : Flag M,
      (∀ χ v, hodgeNorm Q (component hc χ v : B) ≤ 2 * hodgeNorm Q v) →
      ∃ (m : ℕ) (R : B →ₗ[ℂ] (Fin m → ℂ)) (σ : Fin m → Character T),
        (∀ v, ‖R v‖ ≤ 2 * hodgeNorm Q v) ∧ (∀ v, hodgeNorm Q v ≤ K * ‖R v‖) ∧
        ∀ x y : B, ∀ f : Character T → ℂ,
          (∀ χ, component hc χ y = f χ • component hc χ x) →
          ∀ j, R y j = f (σ j) * R x j := by
  let k := finrank ℂ B
  let I := Character T × Fin k
  let N : ℝ := Fintype.card (Character T)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * (k + 1 : ℝ) + 1,by positivity,fun Q hj ↦ ?_⟩
  obtain ⟨e,he⟩ := exists_hodge_coordinates Q rfl
  let b := (Fintype.equivFin I).symm
  let R : B →ₗ[ℂ] (Fin (Fintype.card I) → ℂ) := LinearMap.pi fun j ↦
    (EuclideanSpace.proj (b j).2).toLinearMap.comp (e.toLinearMap.comp
      ((block T (b j).1).subtype.comp (component hc (b j).1).toLinearMap))
  refine ⟨_,R,fun j ↦ (b j).1,fun v ↦ ?_,fun v ↦ ?_,fun x y f hf j ↦ ?_⟩
  · rw [← he]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro j
    apply (PiLp.norm_apply_le (e (component hc (b j).1 v : B)) (b j).2).trans
    rw [he,he]; exact hj _ _
  · have hb (χ : Character T) : ‖e (component hc χ v : B)‖ ≤ (k + 1 : ℝ) * ‖R v‖ := by
      rw [EuclideanSpace.norm_eq]
      apply (Real.sqrt_le_iff).mpr; refine ⟨by positivity,?_⟩
      calc
        _ ≤ ∑ _ : Fin k, ‖R v‖ ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          obtain ⟨j,hj'⟩ := b.surjective (χ,i)
          have h := norm_le_pi_norm (R v) j
          change ‖(e (component hc (b j).1 v : B)) (b j).2‖ ≤ _ at h
          rw [hj'] at h
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = (k : ℝ) * ‖R v‖ ^ 2 := by simp
        _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
    rw [← he]
    calc
      ‖e v‖ = ‖∑ χ, e (component hc χ v : B)‖ := by rw [← map_sum,sum_components]
      _ ≤ ∑ χ : Character T, (k + 1 : ℝ) * ‖R v‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun χ _ ↦ hb χ))
      _ = N * (k + 1 : ℝ) * ‖R v‖ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (norm_nonneg _)
  · change (e (component hc (b j).1 y : B)) (b j).2 = f (b j).1 * (e (component hc (b j).1 x : B)) (b j).2
    rw [hf,Submodule.coe_smul_of_tower,map_smul]; rfl

private theorem close_to_step {Q P : Flag M} {p : ℤ} {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hj : ∀ χ v, hodgeNorm Q (component hc χ v : B) ≤ 2 * hodgeNorm Q v)
    (hp : ∀ v, hodgeNorm Q (P.P p v - Q.P p v) ≤ ε * hodgeNorm Q v)
    {x z : B} (hz : z ∈ P.fil p)
    (hs : ∀ χ, hodgeNorm Q (component hc χ (z-x) : B) ≤ ε * hodgeNorm Q (component hc χ x : B)) :
    ∃ y ∈ Q.fil p, hodgeNorm Q (x - y) ≤
      (4 * (Fintype.card (Character T) : ℝ) + 1) * ε * hodgeNorm Q x := by
  obtain ⟨e,he⟩ := exists_hodge_coordinates Q rfl
  let N : ℝ := Fintype.card (Character T)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h0 : 0 ≤ hodgeNorm Q x := Real.sqrt_nonneg _
  have h1 : hodgeNorm Q (z-x) ≤ N * (ε * (2 * hodgeNorm Q x)) := by
    rw [← he (z-x),← nsmul_eq_mul (Fintype.card (Character T)),← Finset.card_univ,
      ← Finset.sum_const]
    conv_lhs => rw [← sum_components hc (z-x)]
    rw [map_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
    rw [he]; exact (hs χ).trans (mul_le_mul_of_nonneg_left (hj χ x) hε.le)
  have h2 : hodgeNorm Q z ≤ hodgeNorm Q (z-x) + hodgeNorm Q x := by
    simpa only [he,← map_sub] using norm_le_norm_sub_add (e z) (e x)
  have h3 := hp z
  rw [P.P_eq hz] at h3
  refine ⟨Q.P p z,Q.P_mem p z,?_⟩
  have h4 : hodgeNorm Q (x-Q.P p z) ≤ hodgeNorm Q (z-x) + hodgeNorm Q (z-Q.P p z) := by
    simpa only [dist_eq_norm,← map_sub,he] using dist_triangle_left (e x) (e (Q.P p z)) (e z)
  have h5 := mul_le_mul_of_nonneg_left h2 hε.le
  have h6 := mul_le_of_le_one_left (show 0 ≤ hodgeNorm Q (z-x) from Real.sqrt_nonneg _) hε'
  change _ ≤ (4*N + 1) * ε * hodgeNorm Q x
  linarith only [h1,h3,h4,h5,h6]

/-- With `d` rows only, test any blockwise rescaling. No component is
required to lie in the filtration. The loss is quadratic in `H`, independent
of the number of Jordan blocks with nearly equal angles. -/
theorem homogeneous_window (M : Model B) (p : ℤ) (d : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ Q : Flag M, finrank ℂ (Q.fil p) = d →
      (∀ χ v, hodgeNorm Q (component hc χ v : B) ≤ 2 * hodgeNorm Q v) →
      ∃ L : B →ₗ[ℂ] (Fin d → ℂ), ∀ (P : Flag M) (x z u v : B) (H : ℝ) (f : Character T → ℂ),
        (∀ w, hodgeNorm Q (P.P p w - Q.P p w) ≤ ε * hodgeNorm Q w) →
        z ∈ P.fil p →
        (∀ χ, hodgeNorm Q (component hc χ (z-x) : B) ≤ ε * hodgeNorm Q (component hc χ x : B)) →
        0 < H → (∀ χ, ‖f χ‖ ≤ H ∧ 1 ≤ H * ‖f χ‖) →
        (∀ χ, component hc χ x = f χ • component hc χ u) → L u = L v →
        hodgeNorm Q u ≤ C * H^2 * hodgeNorm Q v := by
  obtain ⟨K,hK,hobs⟩ := observations hc M
  let G := 4 * (Fintype.card (Character T) : ℝ) + 1
  have hg : 0 < G := by unfold G; positivity
  let ε := min 1 (1 / (2 * ((d:ℝ)+1) * 2 * G * K))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,K * (2 * d) * 2 + 1,he,by positivity,fun Q hr hj ↦ ?_⟩
  obtain ⟨m,R,σ,hup,hlo,hf⟩ := hobs Q hj
  have hi : Function.Injective R := by
    obtain ⟨e,heq⟩ := exists_hodge_coordinates Q rfl
    intro x y hxy
    have h := hlo (x-y)
    rw [map_sub,hxy,sub_self,norm_zero,mul_zero,← heq] at h
    exact sub_eq_zero.mp (e.map_eq_zero_iff.mp (norm_le_zero_iff.mp h))
  obtain ⟨a,_,_,ha⟩ := exists_stable_pivot R hi (Q.fil p)
  subst d
  let L : B →ₗ[ℂ] (Fin (finrank ℂ (Q.fil p)) → ℂ) := LinearMap.pi fun j ↦
    (LinearMap.proj (a j)).comp R
  refine ⟨L,fun P x z u v H f hp hz hs hH hb hxu hL ↦ ?_⟩
  obtain ⟨y,hy,hy'⟩ := close_to_step hc he (min_le_left _ _) hj hp hz hs
  let r : ℝ := finrank ℂ (Q.fil p)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hsmall : 2 * (r+1) * 2 * G * K * ε ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hx := ha x ⟨y,hy,by
    rw [← map_sub]
    calc
      _ ≤ 2 * (r+1) * (2 * (G * ε * (K * ‖R x‖))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hup _).trans (mul_le_mul_of_nonneg_left (hy'.trans
          (mul_le_mul_of_nonneg_left (hlo x) (mul_nonneg hg.le he.le))) (by norm_num))
      _ = 2 * (r+1) * 2 * G * K * ε * ‖R x‖ := by ring
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hsmall⟩
  have hu : ‖R u‖ ≤ H * ‖R x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro j
    apply le_trans _ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (R x) j) hH.le)
    rw [hf u x f hxu,norm_mul,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (hb _).2
  have hv : ‖R x ∘ a‖ ≤ H * ‖R v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro j
    change ‖R x (a j)‖ ≤ _
    rw [hf u x f hxu,show R u (a j) = R v (a j) from congrFun hL j,norm_mul]
    exact mul_le_mul (hb _).1 (norm_le_pi_norm _ _) (norm_nonneg _) hH.le
  have h0 : 0 ≤ hodgeNorm Q v := Real.sqrt_nonneg _
  calc
    _ ≤ K * (H * (2 * r * (H * (2 * hodgeNorm Q v)))) := by
      apply (hlo u).trans; apply mul_le_mul_of_nonneg_left _ hK.le
      apply hu.trans; apply mul_le_mul_of_nonneg_left _ hH.le
      apply hx.trans; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hv.trans (mul_le_mul_of_nonneg_left (hup v) hH.le)
    _ = K * (2*r) * 2 * H^2 * hodgeNorm Q v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) h0
end Readout

#print axioms homogeneous_window

section Residual

def budget (δ s : ℝ) := Real.exp (δ / 32 * (1+s))

def tolerance (A : Finset (Fin n)) (δ : ℝ) := δ / 64 / (A.card + 1 : ℝ)

def residual (χ : Character T) (t : Cn n) : ℂ := ∏ j ∈ A,
  Complex.exp (-((D : ℂ) * weight (χ.val j) - (c.ord χ j : ℂ)) * logBranch A t j)

omit [FiniteDimensional ℂ B] in
theorem split_scalar (χ : Character T) {t : Cn n} (ht : t ∈ sncBox A ρ) :
    scalar A χ.val (stretch A D (logBranch A t)) = residual c χ t * monoFactor A (c.ord χ) t := by
  rw [GeneralSNC.scalar,residual,monoFactor,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have h : t j ^ c.ord χ j = Complex.exp (c.ord χ j * Complex.log (t j)) := by
    rw [Complex.exp_nat_mul,Complex.exp_log ((ht j).2 hj)]
  rw [h,← Complex.exp_add,stretch,ite_eq_left hj,logBranch,ite_eq_left hj]
  congr 1; ring

omit [FiniteDimensional ℂ B] in
theorem residual_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ∀ χ : Character T, ∀ j, |D * weight (χ.val j) - c.ord χ j| < tolerance A δ)
    (hi : i ∈ A) {y : Cn n} (hy : y ∈ sncBox A (min 1 ρ))
    (hmin : ∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) {w : ℂ}
    (hw : Function.update y i w ∈ sncBox A (min 1 ρ))
    (hd : dist (-Complex.log w) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log (min 1 ρ))/2 * δ)
    (χ : Character T) : let H := budget δ (-Real.log ‖y i‖)
      ‖residual c χ (Function.update y i w)‖ ≤ H ∧ 1 ≤ H * ‖residual c χ (Function.update y i w)‖ := by
  let t := Function.update y i w
  let s := -Real.log ‖y i‖
  have hr := norm_pos_iff.mpr ((hy i).2 hi)
  have hρ := hr.trans (hy i).1
  have hc : Real.log (min 1 ρ) ≤ 0 := Real.log_nonpos hρ.le (min_le_left _ _)
  have hs : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hr.le ((hy i).1.trans_le (min_le_left _ _)).le)
  have ht (j : Fin n) (hj : j ∈ A) : |(logBranch A t j).re| ≤ 2 * (1+s) := by
    have hle : Real.log ‖t j‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) ((hw j).1.trans_le (min_le_left _ _)).le
    rw [logBranch,ite_eq_left hj,Complex.neg_re,Complex.log_re,abs_neg,abs_of_nonpos hle]
    by_cases h : j = i
    · subst j; unfold t; rw [Function.update_self]
      have hR : 0 ≤ (s - -Real.log (min 1 ρ))/2 := by
        exact nonneg_of_mul_nonneg_left (dist_nonneg.trans hd) hδ
      rw [dist_eq_norm] at hd
      have ha := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hd)
      rw [Complex.sub_re,Complex.neg_re,Complex.neg_re,Complex.log_re,Complex.log_re] at ha
      have hb := mul_le_of_le_one_right hR hδ'
      unfold s at *; linarith only [hs,hc,ha,hb]
    · unfold t; rw [Function.update_of_ne h]
      unfold s at *; linarith only [hs,Real.log_le_log hr (hmin j hj)]
  let a (j : Fin n) : ℂ := -((D : ℂ) * weight (χ.val j) - (c.ord χ j : ℂ)) * logBranch A t j
  have ha : |(∑ j ∈ A, a j).re| ≤ δ / 32 * (1+s) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ A, tolerance A δ * (2 * (1+s)) := by
        apply Finset.sum_le_sum; intro j hj
        have h : a j = (↑(-(D * weight (χ.val j) - c.ord χ j : ℝ)) : ℂ) * logBranch A t j := by
          unfold a; push_cast; rfl
        rw [h,Complex.re_ofReal_mul,abs_mul,abs_neg]
        exact mul_le_mul (he χ j).le (ht j hj) (abs_nonneg _) ((abs_nonneg _).trans (he χ j).le)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have ht' : 0 ≤ tolerance A δ := by unfold tolerance; positivity
        apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)
          (a := (A.card:ℝ))) (by positivity : 0 ≤ tolerance A δ * (2 * (1+s))))
        rw [← mul_assoc,tolerance,mul_div_cancel₀ _ (by positivity : (A.card + 1 : ℝ) ≠ 0)]
        exact le_of_eq (by ring)
  have heq : residual c χ t = Complex.exp (∑ j ∈ A, a j) := by rw [Complex.exp_sum]; rfl
  change ‖residual c χ t‖ ≤ budget δ s ∧ 1 ≤ budget δ s * ‖residual c χ t‖
  rw [heq,Complex.norm_exp,budget,← Real.exp_add,Real.one_le_exp_iff]
  exact ⟨Real.exp_le_exp.mpr (le_of_abs_le ha),by linarith only [(abs_le.mp ha).1]⟩

/-- The actual full gauge at the test point is obtained from a rescaled input
of the polynomial gauge. The same rescaling works at every other centre. -/
theorem residual_input {t : Cn n} (ht : t ∈ sncBox A ρ) (v : B) :
    ∃ v' : B, polynomialPart hc hu A (stretch A D (logBranch A t)) v' =
        fullGauge hc hu A (stretch A D (logBranch A t)) v ∧
      ∀ x : Cn n, ∀ χ, component hc χ (polynomialPart hc hu A x v') =
        residual c χ t • component hc χ (polynomialPart hc hu A x (diagonal hc c t v)) := by
  let v' := assemble hc (fun χ ↦ residual c χ t • component hc χ (diagonal hc c t v))
  have h (χ) : component hc χ v' = residual c χ t • component hc χ (diagonal hc c t v) := by
    change (assemble hc).symm (assemble hc _) χ = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨v',?_,fun x χ ↦ by rw [component_part,component_part,h,map_smul]⟩
  apply (assemble hc).symm.injective; funext χ
  change component hc χ _ = component hc χ _
  rw [component_part,h,component_diagonal,map_smul,map_smul,smul_smul,component_gauge,
    blockGauge_apply,split_scalar c χ ht]
end Residual

#print axioms residual_bound
#print axioms residual_input

section Annulus
open private widths angle annulus_log solve_circle from DengRankDisk
variable {d : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Spend half the Schwarz window on the two residual factors. -/
private theorem spare_width {δ ε C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε)
    (k : ℕ) (c R₀ : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℝ, 8 ≤ q ∧ 3 * (C * (1 + |s|)^k)^2 * budget δ s ^ 2 ≤ q * ε ∧
      R₀ ≤ (s-c)/2 ∧ Real.log q + 1 < s-c ∧
      Real.log q + 1 + 2*Real.pi ≤ (s-c)/2 * δ := by
  filter_upwards [widths (C := C) (half_pos hδ) hε k c R₀, eventually_ge_atTop 0,
    eventually_ge_atTop (2*c + 2)] with s hs hs₀ hs₁
  obtain ⟨q,hq,hb,hr,ho,hd⟩ := hs
  have hq' : 0 < q := by linarith
  have h1 : 1 ≤ budget δ s := Real.one_le_exp_iff.mpr (by positivity)
  have hp := zero_lt_one.trans_le h1
  refine ⟨q * budget δ s ^ 2, hq.trans (le_mul_of_one_le_right hq'.le (one_le_pow₀ h1)),?_,hr,?_⟩
  · rw [mul_right_comm q]; exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hlog : Real.log (q * budget δ s ^ 2) + 1 + 2*Real.pi ≤ (s-c)/2 * δ := by
    rw [Real.log_mul hq'.ne' (pow_pos hp _).ne',Real.log_pow,budget,Real.log_exp]
    push_cast
    linarith only [hd,mul_le_mul_of_nonneg_right (show 1+s ≤ 4*(s-c) by linarith) hδ.le]
  have hle := mul_le_of_le_one_right (show 0 ≤ (s-c)/2 by linarith) hδ'
  exact ⟨by linarith only [hlog,Real.pi_pos,hle,hs₀,hs₁],hlog⟩

/-- Convert the readouts with the full product of logarithms into analytic
annular lifts. Only the shortest axis moves; the constants may depend on its
index but are uniform in all the other degenerating coordinates. -/
theorem annular_with_budget {E : Cn n → Submodule ℂ W} (hρ : 0 < ρ)
    (hc : ∀ y ∈ sncBox A ρ, HasColumns E d y)
    (hw : ∀ i ∈ A, ∃ (δ R₀ C : ℝ) (k : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ᶠ y in 𝓝[sncBox A ρ] (0 : Cn n),
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 → (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) → ∃ L : W →ₗ[ℂ] (Fin d → ℂ),
      ∀ z : ℂ, Function.update y i z ∈ sncBox A ρ →
        dist (-Complex.log z) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 * δ →
        ∀ u ∈ E (Function.update y i z), ∀ v, L u = L v →
          ‖u‖ ≤ 3 * (C * logs A y ^ k)^2 * budget δ (-Real.log ‖y i‖)^2 * ‖v‖) : AnnularLifts A E := by
  intro j hj ε hε
  obtain ⟨δ,R₀,C,k,hδ,hδ',hC,hw⟩ := hw j hj
  rw [← snc_nhds_eq_regular _ hρ]
  have ht : Tendsto (fun y : Cn n ↦ ‖y j‖) (𝓝[sncBox A ρ] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuous_apply j : Continuous (fun y : Cn n ↦ y j)).norm.tendsto
        0).mono_left (nhdsWithin_le_nhds (s := sncBox A ρ))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact norm_pos_iff.mpr ((hy j).2 hj)
  have htop : Tendsto (fun y : Cn n ↦ -Real.log ‖y j‖) (𝓝[sncBox A ρ] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  have hs : ∀ᶠ y in 𝓝[sncBox A ρ] (0 : Cn n), ∀ l, ‖y l‖ ≤ 1 := by
    apply eventually_all.mpr
    intro l
    exact (((continuous_apply l : Continuous (fun y : Cn n ↦ y l)).norm.tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simp)
  filter_upwards [hw,self_mem_nhdsWithin,hs,
    htop.eventually (spare_width (C := C) hδ hδ' hε (A.card*k) (-Real.log ρ) R₀)] with y hy hb hs hq hm v hv
  obtain ⟨q,hq,hK,hR,hout,hd⟩ := hq
  obtain ⟨L,hL⟩ := hy hR hm
  have hr := norm_pos_iff.mpr ((hb j).2 hj)
  let K := 3 * (C * logs A y ^ k)^2 * budget δ (-Real.log ‖y j‖)^2
  have hK' : K ≤ q * ε := by
    rw [pow_mul] at hK
    have hl : 0 ≤ logs A y := zero_le_one.trans (one_le_logs A y)
    apply le_trans _ hK
    unfold K
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    gcongr
    exact logs_minimum hr hs hm
  have hx (z : ℂ) (hz : ‖z‖ ∈ Set.Icc (‖y j‖/q) (q*‖y j‖)) :
      ∀ᶠ w in 𝓝 z, HasColumns E d (Function.update y j w) ∧ ∀ u ∈ E (Function.update y j w),
        ∀ v, L u = L v → ‖u‖ ≤ K * ‖v‖ := by
    filter_upwards [annulus_log hr hq hz] with w ha
    have hm : Function.update y j w ∈ sncBox A ρ := by
      intro l; by_cases eq : l = j
      · subst l; rw [Function.update_self]
        refine ⟨(Real.log_lt_log_iff ha.1 hρ).mp ?_,fun _ ↦ norm_pos_iff.mp ha.1⟩
        linarith only [hout,(abs_lt.mp ha.2).2]
      · rw [Function.update_of_ne eq]; exact hb l
    exact ⟨hc _ hm,hL w hm (angle.trans (by linarith only [ha.2,hd]))⟩
  obtain ⟨f,hf,ha⟩ := solve_circle L hr hq hx v hv
  refine ⟨q,f,hq,hf,fun z hz ↦ ⟨(ha z hz).1,(ha z hz).2.1⟩,?_⟩
  intro z hz
  have he : ‖y j‖/q ≤ q*‖y j‖ := (div_le_iff₀ (by linarith : 0 < q)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ q^2) hr.le])
  have hz' : ‖z‖ ∈ Set.Icc (‖y j‖/q) (q*‖y j‖) := hz.elim
    (fun h ↦ ⟨h.ge,h.le.trans he⟩) (fun h ↦ ⟨he.trans h.ge,h.le⟩)
  exact (ha z hz').2.2.trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg v))
end Annulus


/-- Passing to a finite cover costs no relative radius, even with a
nonzero half-plane offset. -/
theorem stretched_window {δ R₀ : ℝ} (hd : 0 < D) (hδ : 0 < δ) (hr : 0 < R₀)
    (hρ : 0 < ρ) (hi : i ∈ A) {y : Cn n} {w : ℂ}
    (hx : R₀ ≤ (-Real.log ‖y i‖ - -Real.log (min 1 ρ))/2)
    (hw : dist (-Complex.log w) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log (min 1 ρ))/2 * δ) :
    let x := stretch A D (logBranch A y)
    let z := stretch A D (logBranch A (Function.update y i w))
    R₀ ≤ ((x i).re - -Real.log ρ)/2 ∧ dist (z i) (x i) ≤ ((x i).re - -Real.log ρ)/2 * δ ∧
    Function.update x i (z i) = z := by
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hc : Real.log (min 1 ρ) ≤ 0 := Real.log_nonpos (lt_min one_pos hρ).le (min_le_left _ _)
  have hc' : Real.log (min 1 ρ) ≤ Real.log ρ := Real.log_le_log (lt_min one_pos hρ) (min_le_right _ _)
  have hle : (D:ℝ) * ((-Real.log ‖y i‖ - -Real.log (min 1 ρ))/2) ≤
      ((stretch A D (logBranch A y) i).re - -Real.log ρ)/2 := by
    simp only [stretch,ite_eq_left hi,logBranch,Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero,Complex.neg_re,Complex.log_re]
    linarith only [hc',le_mul_of_one_le_left (neg_nonneg.mpr hc) hD]
  refine ⟨(hx.trans (le_mul_of_one_le_left (hr.trans_le hx).le hD)).trans hle,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right hle hδ.le)
    simp only [stretch,ite_eq_left hi,logBranch,Function.update_self,dist_eq_norm,← mul_sub,
      norm_mul,Complex.norm_natCast]
    rw [mul_assoc]
    rw [dist_eq_norm] at hw
    exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
  · funext j; by_cases hj : j = i
    · subst j; rw [Function.update_self]
    · simp [stretch,logBranch,hj]

#print axioms annular_with_budget
#print axioms stretched_window
end Higgs.Plucker.RankClumping

open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
open Higgs.Plucker.Transverse Higgs.Plucker.RankDisk Higgs.Plucker.RankCross Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {i : Fin n} {axes : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ axes ρ s)
open Higgs.Plucker.RankArbitrary
open scoped InnerProductSpace
attribute [local instance] charsFintype

open Higgs.Plucker.RankClumping
open Higgs.Plucker.RankMixed (stretch stretch_mem polynomialPart moderate_stretch cover_mem project_stretch)
variable {D : ℕ}

/-- On the actual logarithmic box each transition is nearly unitary in the
metric *at* the point, uniformly in all other degeneration rates. -/
private theorem stretched_near (hD : 0 < D) (i : Fin n) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ y in 𝓝[sncBox axes (min 1 ρ)] (0 : Cn n), ∀ v,
      let A := m.q (stretch axes D (logBranch axes y))
      hodgeNorm A (m.transition i v)^2 ≤ K * hodgeNorm A v^2 ∧
      hodgeNorm A v^2 ≤ K * hodgeNorm A (m.transition i v)^2 := by
  by_cases hi : i ∈ axes
  · obtain ⟨R₀,hR⟩ := turn_comparison (r.markedModel h a m.u) hK
    have ht : Tendsto (fun y : Cn n ↦ ‖y i‖) (𝓝[sncBox axes (min 1 ρ)] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((continuous_apply i : Continuous (fun y : Cn n ↦ y i)).norm.tendsto
          0).mono_left (nhdsWithin_le_nhds (s := sncBox axes (min 1 ρ)))
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact norm_pos_iff.mpr ((hy i).2 hi)
    have htop : Tendsto (fun y : Cn n ↦ -Real.log ‖y i‖) (𝓝[sncBox axes (min 1 ρ)] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
    filter_upwards [self_mem_nhdsWithin,htop.eventually (eventually_ge_atTop
      (2 * R₀ - Real.log ρ))] with y hy hx
    let t (w : ℂ) := Function.update (stretch axes D (logBranch axes y)) i w
    have hm (w : ℂ) (hw : -Real.log ρ < w.re) : t w ∈ logBox axes ρ := by
      intro j; by_cases hj : j = i
      · subst j; simpa [t,logDomain,hi] using hw
      · unfold t; rw [Function.update_of_ne hj]; exact stretch_mem hD (m.hs.trans m.hsρ) (logBranch_mem hy) j
    have ht' (w : ℂ) : AnalyticAt ℂ t w := by
      apply analyticAt_pi_iff.mpr
      intro j; by_cases hj : j = i
      · subst j; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne hj]; exact analyticAt_const
    have hd (w : ℂ) (hw : -Real.log ρ < w.re) (v : Cn k) :
        hodgeNorm (m.q (t (w+Unipotent.turn))) (m.transition i v) = hodgeNorm (m.q (t w)) v := by
      have he : t (w+Unipotent.turn) = step i (t w) := by
        funext j; by_cases hj : j = i
        · subst j; simp [t]
        · simp [t,Function.update_of_ne hj,step_other hj]
      rw [he]; exact m.transition_isometry hi (hm w hw) v
    have hx' : R₀ ≤ ((stretch axes D (logBranch axes y) i).re - -Real.log ρ)/2 := by
      have h1 : (1:ℝ) ≤ D := by exact_mod_cast hD
      have hn : 0 ≤ -Real.log ‖y i‖ := neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
        ((hy i).1.trans_le (min_le_left _ _)).le)
      simp only [stretch,ite_eq_left hi,logBranch,Complex.mul_re,Complex.natCast_re,
        Complex.natCast_im,zero_mul,sub_zero,Complex.neg_re,Complex.log_re]
      linarith only [hx,le_mul_of_one_le_left hn h1]
    have hb := hR (-Real.log ρ) (m.q ∘ t) (m.transition i)
      (fun w hw ↦ (m.horiz _ (hm w hw)).comp (ht' w)) hd _ hx'
    simpa only [Function.comp_apply,t,Function.update_eq_self] using hb
  · filter_upwards with y v
    rw [show m.transition i = 1 by simp [transition,hi],Module.End.one_apply]
    exact ⟨le_mul_of_one_le_left (sq_nonneg _) hK.le,le_mul_of_one_le_left (sq_nonneg _) hK.le⟩

/-- Simultaneously for all distinct joint characters, all unit-ball vectors,
and every choice of isometric coordinates at the moving centre. -/
private theorem stretched_orthogonal (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[sncBox axes (min 1 ρ)] (0 : Cn n), ∀ χ ψ : Character m.transition, χ ≠ ψ →
      ∀ e : Cn k ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k),
      (∀ u, ‖e u‖ = hodgeNorm (m.q (stretch axes D (logBranch axes y))) u) →
      ∀ v ∈ block m.transition χ, ∀ w ∈ block m.transition ψ,
        ‖e v‖ ≤ 1 → ‖e w‖ ≤ 1 → ‖⟪e v,e w⟫_ℂ‖ ≤ ε := by
  apply eventually_all.mpr; intro χ
  apply eventually_all.mpr; intro ψ
  by_cases hne : χ = ψ
  · exact Eventually.of_forall fun _ h ↦ (h hne).elim
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show χ.val ≠ ψ.val from fun e ↦ hne (Subtype.ext e))
  obtain ⟨K,hK,h⟩ := primary_separation (M := r.markedModel h a m.u)
    (m.character_unit χ i) hi k hε
  filter_upwards [m.stretched_near hD i hK] with y hy _ e he v hv w hw
  exact h _ _ hy e he v (block_le χ i hv) w (block_le ψ i hw)

/-- Uniform control in the moving Hodge norm, including nontrivial Jordan
blocks, irrational weights and points with arbitrarily unequal depths. -/
theorem stretched_projection_bound (hD : 0 < D) :
    ∀ᶠ y in 𝓝[sncBox axes (min 1 ρ)] (0 : Cn n), ∀ χ : Character m.transition, ∀ v : Cn k,
      let A := m.q (stretch axes D (logBranch axes y))
      hodgeNorm A (component m.commute χ v : Cn k) ≤ 2 * hodgeNorm A v := by
  let N : ℝ := Fintype.card (Character m.transition)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let ε := 1 / (2 * (N + 1))
  have he : 0 < ε := by unfold ε; positivity
  have he' : N * ε ≤ 1/2 := by
    unfold ε; rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2 * (N + 1))]; linarith
  filter_upwards [m.stretched_orthogonal hD he] with y hy χ v
  obtain ⟨e,heq⟩ := exists_hodge_coordinates (m.q (stretch axes D (logBranch axes y))) (finrank_fin_fun ℂ)
  have hb := projection_bound m.commute e he he' (fun i j hij ↦ hy i j hij e heq) χ v
  rwa [heq,heq] at hb

private theorem log_rank (p : ℤ) {z : Cn n} (hz : z ∈ logBox axes ρ) :
    finrank ℂ ((m.q z).fil p) = m.rankAtCenter p := by
    have hρ := m.hs.trans m.hsρ
    have ht := logProjection_mem hρ hz
    let w := logBranch axes (logProjection axes z)
    have hw : w ∈ logBox axes ρ := logBranch_mem ht
    have he : r.v (m.σ w) = r.v (m.σ z) := by
      unfold w; rw [m.proj _ hw,m.proj _ hz,logProjection_branch ht]
    let e := (r.markingToFibre a (m.σ w)).trans (r.markingToFibre a (m.σ z)).symm
    have hmap : ((m.q w).fil p).map e.toLinearMap = (m.q z).fil p := by
      ext v
      obtain ⟨u,rfl⟩ := e.surjective v
      have hmem : e u ∈ ((m.q w).fil p).map e.toLinearMap ↔ u ∈ (m.q w).fil p := by
        constructor
        · rintro ⟨v,hv,heq⟩; exact e.injective heq ▸ hv
        · exact fun hu ↦ ⟨u,hu,rfl⟩
      rw [hmem]
      change u ∈ (m.q w).fil p ↔ e u ∈ (m.q z).fil p
      rw [m.fil _ hw,m.fil _ hz]
      exact r.marked_step_iff_of_coord h a he
        ((r.markingToFibre a (m.σ z)).apply_symm_apply (r.markingToFibre a (m.σ w) u)).symm p
    rw [← hmap,← (e.submoduleMap ((m.q w).fil p)).finrank_eq]
    exact m.rank_eq ht p

/-- Move from the principal branch to the stretched logarithm *before*
splitting off the residual. Only the whole vector belongs to the step. -/
private theorem clump_mem (c : Orders m.transition axes D) (p : ℤ) {y : Cn n}
    (hy : y ∈ sncBox axes (min 1 ρ)) {u : Cn k}
    (hu : u ∈ upstairs m.commute c (m.gauged p) y) :
    let z := stretch axes D (logBranch axes y)
    ∃ v : Cn k, polynomialPart m.commute m.character_unit axes z v ∈ (m.q z).fil p ∧
      ∀ x χ, component m.commute χ (polynomialPart m.commute m.character_unit axes x v) =
        residual c χ y • component m.commute χ (polynomialPart m.commute m.character_unit axes x u) := by
  let z := stretch axes D (logBranch axes y)
  have hz : z ∈ logBox axes ρ := stretch_mem c.pos (m.hs.trans m.hsρ) (logBranch_mem hy)
  have he : logProjection axes z = RankMixed.cover axes D y := by
    unfold z; rw [project_stretch,logProjection_branch hy]
  have ht := cover_mem c.pos hy
  obtain ⟨v,hv,rfl⟩ := hu
  have hb := logBranch_mem ht
  have he' : r.v (m.σ (logBranch axes (RankMixed.cover axes D y))) = r.v (m.σ z) := by
    rw [m.proj _ hb,m.proj _ hz,logProjection_branch ht,he]
  have hf := m.generalFrame_down hz
  rw [he] at hf
  have hv' := (m.mem_gauged p v).mp hv
  rw [m.fil _ hb] at hv'
  have hu' : fullGauge m.commute m.character_unit axes z v ∈ (m.q z).fil p := by
    rw [m.fil _ hz]
    exact (r.marked_step_iff_of_coord h a he' (DFunLike.congr_fun hf v) p).mp hv'
  obtain ⟨w,heq,hscale⟩ := residual_input m.commute m.character_unit c hy v
  exact ⟨w,heq.symm ▸ hu',hscale⟩

#print axioms stretched_projection_bound
#print axioms clump_mem

/-- Choose the window before the common return time. In particular, no
coincidence of phases on the cover and no invariant step are required. -/
theorem clumped_annular (p : ℤ) :
    ∃ D, ∃ c : Orders m.transition axes D, AnnularLifts axes (upstairs m.commute c (m.gauged p)) := by
  obtain ⟨ε,J₁,hε,hJ,hread⟩ := homogeneous_window m.commute (r.markedModel h a m.u) p
    (m.rankAtCenter p)
  choose δ R hδ hR hwin using fun i : ↥axes ↦
    slice_window m.commute m.character_unit i.property p hε m.horiz
      (fun _ hz ↦ m.transition_isometry i.property hz)
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ δ i := eventually_all.mpr fun i ↦
    (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le
  obtain ⟨d,hd,hle⟩ := (Eventually.and (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin) hsmall).exists
  let γ := min 1 d
  have hγ : 0 < γ := lt_min one_pos hd
  have hγ' : γ ≤ 1 := min_le_left _ _
  have hγδ (i) : γ ≤ δ i := (min_le_right _ _).trans (hle i)
  obtain ⟨D,c,he⟩ := orders_exist m.transition axes
    (show 0 < tolerance axes γ by unfold tolerance; positivity)
  have hρ := m.hs.trans m.hsρ
  let Rbox := min 1 ρ
  have hRbox : 0 < Rbox := lt_min one_pos hρ
  let Q := m.q ∘ stretch axes D
  have hQ (z : Cn n) (hz : z ∈ logBox axes Rbox) : HAt Q z :=
    (m.horiz _ (stretch_mem c.pos hρ hz)).comp (RankMixed.stretch_analytic axes D z)
  obtain ⟨C,l,hC,hbound⟩ := hodge_logs hQ (half_pos hRbox) (half_lt_self hRbox)
    (moderate_stretch m.commute m.character_unit axes D Rbox)
  refine ⟨D,c,annular_with_budget hRbox (fun y hy ↦ upstairs_columns m.commute c hy
    (m.hasColumns_fullGauge p (cover_mem c.pos hy))) ?_⟩
  intro i hi
  let j : ↥axes := ⟨i,hi⟩
  refine ⟨γ,R j,(J₁+1)*C,l,hγ,hγ',by positivity,?_⟩
  filter_upwards [hbound,m.stretched_projection_bound c.pos,self_mem_nhdsWithin]
    with y hy hj hb hx hmin
  let x := stretch axes D (logBranch axes y)
  let g := polynomialPart m.commute m.character_unit axes x
  have hxbox : x ∈ logBox axes ρ := stretch_mem c.pos hρ (logBranch_mem hb)
  obtain ⟨L,hL⟩ := hread (m.q x) (m.log_rank p hxbox) hj
  refine ⟨L.comp g.toLinearMap,?_⟩
  intro w hw hd u hu v huv
  let z := stretch axes D (logBranch axes (Function.update y i w))
  let g' := polynomialPart m.commute m.character_unit axes z
  obtain ⟨hx',hd',heq⟩ := stretched_window c.pos hγ (hR j) hρ hi hx hd
  have hw' := hwin j x hxbox hx' (z i)
    (hd'.trans (mul_le_mul_of_nonneg_left (hγδ j) ((hR j).trans_le hx').le))
  have heq' : Function.update x j.val (z i) = z := heq
  dsimp only at hw'
  rw [heq'] at hw'
  obtain ⟨b,hb',hscale⟩ := m.clump_mem c p hw hu
  let H₀ := budget γ (-Real.log ‖y i‖)
  have hmain := hL (m.q z) (g b) (g' b) (g u) (g v) H₀
    (fun χ ↦ residual c χ (Function.update y i w)) hw'.1 hb' (fun χ ↦ hw'.2 χ b)
    (Real.exp_pos _) (residual_bound c hγ hγ' he hi hb hmin hw hd) (hscale x) huv
  let K := C * logs axes y ^ l
  have hk : 0 ≤ K := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _)
  have hJ' : J₁ ≤ 3 * (J₁+1)^2 := by nlinarith
  calc
    ‖u‖ ≤ K * hodgeNorm (m.q x) (g u) := (hy u).2
    _ ≤ K * (J₁ * H₀^2 * (K * ‖v‖)) := mul_le_mul_of_nonneg_left (hmain.trans
      (mul_le_mul_of_nonneg_left (hy v).1 (by positivity))) hk
    _ = J₁ * K^2 * H₀^2 * ‖v‖ := by ring
    _ ≤ 3 * (J₁+1)^2 * K^2 * H₀^2 * ‖v‖ := by gcongr
    _ = _ := by unfold K H₀; ring

/-- Exact limiting rank for the original corrected step, along all joint
approaches on the SNC box, for arbitrary complex monodromy. -/
theorem arbitrary_limit (p : ℤ) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n)) (m.gauged p)) = m.rankAtCenter p := by
  obtain ⟨D,c,hAnn⟩ := m.clumped_annular p
  apply descend_limit m.commute c (m.hs.trans m.hsρ) (fun _ ht ↦ m.hasColumns_fullGauge p ht)
  have hR := lt_min one_pos (m.hs.trans m.hsρ)
  rw [snc_nhds_eq_regular _ hR]
  refine (finrank_limitSpan_of_minimum ?_ ?_ hAnn.minimum).le
  · rw [← snc_nhds_eq_regular _ hR]
    filter_upwards [self_mem_nhdsWithin] with t ht using
      upstairs_columns m.commute c ht (m.hasColumns_fullGauge p (cover_mem c.pos ht))
  · rw [← snc_nhds_eq_regular _ hR]
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Submodule.finrank_map_le _ _).trans_eq (m.gauged_rank p (cover_mem c.pos ht))
end BoxMarking

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
/-- The chart's actual period data suffice at every filtration index. -/
theorem rankBound_arbitrary (p : ℤ) : I.RankBound p :=
  (I.m.arbitrary_limit p).le
end GeneralChart

/-- On the resolved sheet even the crossing stalks have the prescribed
local basis size. No separate bound on the cluster planes is needed. -/
theorem generalFlag_freeAt_arbitrary (p : ℤ) (x : D.Z.ratPt) :
    (r.generalFlag h D p).mod.FreeAt x (Fin ((r.generalChart h D x).m.rankAtCenter p)) :=
  r.generalFlag_freeAt h D p x ((r.generalChart h D x).rankBound_arbitrary p)

/-- Every step of the actual prolonged filtration is a holomorphic vector
bundle, without a boundary rank hypothesis. -/
theorem generalFlag_vb_arbitrary (p : ℤ) : (r.generalFlag h D p).mod.VB :=
  r.generalFlag_vb h D p (fun x _ _ _ ↦ (r.generalChart h D x).rankBound_arbitrary p)
end SelectedFrame.Restriction

#print axioms SelectedFrame.Restriction.BoxMarking.clumped_annular
#print axioms SelectedFrame.Restriction.BoxMarking.arbitrary_limit
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_arbitrary
#print axioms SelectedFrame.Restriction.generalFlag_freeAt_arbitrary
#print axioms SelectedFrame.Restriction.generalFlag_vb_arbitrary
end Positive.Active
