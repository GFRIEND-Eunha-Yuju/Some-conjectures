import DengBaseGauge
import HiggsGeneralSNC

/-! # Limiting ranks of the corrected filtration on the actual base

A rank-sized projection may degenerate on the punctured box. A bound strictly
below a first pole suffices: analytic interpolation removes that pole, and a
closed incidence argument identifies *all* limiting vectors. Only distinct,
proper nonzero steps have to be tested.

For arbitrary joint spectrum the full gauge supplies descent and the logarithmic
part supplies a two-sided growth estimate. Using a single joint block per row
compares their determinants without assuming that any filtration step splits.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open PolyDisc Deng Higgs.Plucker Higgs.Plucker.Unipotent Higgs.Plucker.VolumeBound

namespace Higgs.Plucker.Transverse
variable {T : Type*} {l : Filter T} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {d n : ℕ} {E E' : T → Submodule ℂ W}

omit [FiniteDimensional ℂ W] in
theorem limitSpan_mono_eventually (h : ∀ᶠ t in l, E t ≤ E' t) :
    limitSpan l E ≤ limitSpan l E' := by
  apply Submodule.span_mono
  intro x hx U hU
  exact ((hx U hU).and_eventually h).mono fun t ⟨⟨w,hw,he⟩,ht⟩ ↦ ⟨w,hw,ht he⟩

omit [FiniteDimensional ℂ W] in
theorem limitSpan_eq_bot_of_eventually (h : ∀ᶠ t in l, E t = ⊥) : limitSpan l E = ⊥ := by
  refine bot_unique (Submodule.span_le.mpr ?_)
  intro x hx
  change x = 0
  by_contra hne
  obtain ⟨t,⟨w,hw,he⟩,ht⟩ := ((hx {w | w ≠ 0} (isOpen_ne.mem_nhds hne)).and_eventually h).exists
  rw [ht] at he
  exact hw he

/-- A continuous limit of normalized columns controls arbitrary cluster
vectors, including those obtained by unbounded changes of generators. -/
theorem limitSpan_eq_of_normalized [l.NeBot] (L : W →ₗ[ℂ] (Fin d → ℂ))
    {u : T → Fin d → W} {v : Fin d → W} (hu : Tendsto u l (𝓝 v))
    (hn : ∀ᶠ t in l, (∀ i, L (u t i) = Pi.basisFun ℂ (Fin d) i) ∧
      Submodule.span ℂ (Set.range (u t)) = E t) :
    limitSpan l E = Submodule.span ℂ (Set.range v) := by
  let F : W × (Fin d → W) → W := fun z ↦ (∑ i, L z.1 i • z.2 i) - z.1
  have hF : Continuous F := by
    have hc := L.continuous_of_finiteDimensional
    unfold F
    fun_prop
  have hr : ∀ᶠ t in l, ∀ w ∈ E t, F (w,u t) = 0 := by
    filter_upwards [hn] with t ht w hw
    rw [← ht.2] at hw
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    have hc : L (∑ i, c i • u t i) = c := by
      simp only [map_sum,map_smul,ht.1]
      simpa only [Pi.basisFun_repr] using (Pi.basisFun ℂ (Fin d)).sum_repr c
    simp only [F,hc,sub_self]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro x hx
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨L x,sub_eq_zero.mp ?_⟩
    change F (x,v) = 0
    by_contra hne
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hF.continuousAt.eventually_ne hne)
    obtain ⟨t,⟨w,hw,he⟩,ht,hv⟩ := ((hx U hU).and_eventually (hr.and (hu.eventually hV))).exists
    exact hUV (show (w,u t) ∈ U ×ˢ V from ⟨hw,hv⟩) (ht w he)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    intro U hU
    apply Eventually.frequently
    filter_upwards [hn, (tendsto_pi_nhds.mp hu i).eventually hU] with t ht hv
    refine ⟨u t i,hv,?_⟩
    rw [← ht.2]
    exact Submodule.subset_span (Set.mem_range_self i)

theorem finrank_limitSpan_of_normalized [l.NeBot] (L : W →ₗ[ℂ] (Fin d → ℂ))
    {u : T → Fin d → W} {v : Fin d → W} (hu : Tendsto u l (𝓝 v))
    (hi : ∀ᶠ t in l, ∀ w ∈ E t, L w = 0 → w = 0)
    (hn : ∀ᶠ t in l, ∀ i, u t i ∈ E t ∧ L (u t i) = Pi.basisFun ℂ (Fin d) i) :
    finrank ℂ (limitSpan l E) = d := by
  have hL (i) : L (v i) = Pi.basisFun ℂ (Fin d) i :=
    tendsto_nhds_unique_of_eventuallyEq
      ((L.continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.mp hu i))
      tendsto_const_nhds (hn.mono fun _ h ↦ (h i).2)
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp L
    rw [show L ∘ v = ⇑(Pi.basisFun ℂ (Fin d)) from funext hL]
    exact (Pi.basisFun ℂ (Fin d)).linearIndependent
  rw [limitSpan_eq_of_normalized (E := E) L hu ?_,finrank_span_eq_card hv,Fintype.card_fin]
  filter_upwards [hi,hn] with t ht htn
  have he : ∀ i, L (u t i) = Pi.basisFun ℂ (Fin d) i := fun i ↦ (htn i).2
  refine ⟨he,le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (htn i).1)) ?_⟩
  intro w hw
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨L w,sub_eq_zero.mp (ht _
    ((E t).sub_mem ((E t).sum_mem fun i _ ↦ (E t).smul_mem _ (htn i).1) hw) ?_)⟩
  simp only [map_sub,map_sum,map_smul,he,sub_eq_zero]
  simpa only [Pi.basisFun_repr] using (Pi.basisFun ℂ (Fin d)).sum_repr (L w)

variable {A : Finset (Fin n)} {ρ : ℝ}

theorem snc_nhds_eq_regular (A : Finset (Fin n)) (hρ : 0 < ρ) :
    𝓝[sncBox A ρ] (0 : Cn n) = 𝓝[regularAxes A] (0 : Cn n) := by
  apply le_antisymm
  · exact nhdsWithin_mono _ fun _ ht ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦ (ht i).2 hi
  · exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (eventually_sncBox A (show (0 : Cn n) ∈ interiorBox n ρ from fun i ↦ by simpa using hρ)))

/-- The sub-first-pole bound on a fixed projection implies exact limiting rank.
No hypothesis at a point of the deleted divisor is needed. -/
theorem finrank_limitSpan_of_subpole {U : Cn n → Submodule ℂ W} (hρ : 0 < ρ)
    (L : W →ₗ[ℂ] (Fin d → ℂ)) (hv : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), HasColumns U d t)
    {ε C : ℝ} (hε : ε < 1) (hb : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ w ∈ U t,
      ‖w‖ ≤ C * ‖∏ i ∈ A, t i‖ ^ (-ε) * ‖L w‖) :
    finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) U) = d := by
  rw [snc_nhds_eq_regular A hρ] at hv hb ⊢
  let : (𝓝[regularAxes A] (0 : Cn n)).NeBot := offAxes_neBot A _
  obtain ⟨u,ha,hi,_,he⟩ := germs_of_subpole L hv hε hb
  have hx := limitSpan_eq_of_normalized (E := U) L
    (ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := regularAxes A)))
    (he.mono fun _ h ↦ ⟨h.1,h.2.2⟩)
  rw [hx,finrank_span_eq_card hi,Fintype.card_fin]

/-- Extract exactly as many rows as the dimension allows, from *any*
separating class of forms. No simultaneous eigenbasis of the step is needed. -/
theorem exists_separating_rows {ι : Type} [Zero ι] (P : (W →ₗ[ℂ] ℂ) → ι → Prop)
    (h0 : P 0 0) (hs : ∀ x : W, x ≠ 0 → ∃ L i, P L i ∧ L x ≠ 0)
    (U : Submodule ℂ W) (hd : finrank ℂ U ≤ d) :
    ∃ (a : ℕ → W →ₗ[ℂ] ℂ) (b : ℕ → ι), (∀ j, P (a j) (b j)) ∧
      ∀ x ∈ U, readout a d x = 0 → x = 0 := by
  induction d generalizing U with
  | zero =>
    have h := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    subst U
    exact ⟨0,0,fun _ ↦ h0,fun _ hx _ ↦ hx⟩
  | succ d ih =>
    by_cases hu : U = ⊥
    · subst U; exact ⟨0,0,fun _ ↦ h0,fun _ hx _ ↦ hx⟩
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
    obtain ⟨L,i,hL,hi⟩ := hs x hne
    have hlt : U ⊓ LinearMap.ker L < U := inf_lt_left.mpr fun h ↦ hi (h hx)
    have hl := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨a,b,ha,hb⟩ := ih (U ⊓ LinearMap.ker L) (by omega)
    refine ⟨(fun j ↦ Nat.casesOn j L a),(fun j ↦ Nat.casesOn j i b),?_,?_⟩
    · rintro (_|j)
      · exact hL
      · exact ha j
    · intro y hy he
      exact hb y ⟨hy,congrFun he 0⟩ (funext fun j ↦ congrFun he j.succ)

/-- Uniform two-sided bounds for the same separating class of rows. -/
theorem exists_uniform_separating_rows {ι : Type} [Zero ι] (P : (W →ₗ[ℂ] ℂ) → ι → Prop)
    (h0 : P 0 0) (hs : ∀ x : W, x ≠ 0 → ∃ L i, P L i ∧ L x ≠ 0)
    {S : Finset ℤ} {r : ℤ → ℕ} {U : ℤ → T → Submodule ℂ W}
    (hd : ∀ p ∈ S, finrank ℂ (limitSpan l (U p)) ≤ r p) :
    ∃ (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (b : ℤ → ℕ → ι) (C : ℝ), 0 < C ∧
      (∀ p ∈ S, ∀ j, P (a p j) (b p j)) ∧ ∀ᶠ t in l, ∀ p ∈ S, ∀ w ∈ U p t,
        ‖w‖ ≤ C * ‖readout (a p) (r p) w‖ ∧ ‖readout (a p) (r p) w‖ ≤ C * ‖w‖ := by
  choose a b ha hi using fun p : ↥S ↦ exists_separating_rows P h0 hs _ (hd p p.property)
  choose c hc h using fun p : ↥S ↦ uniform_inverse _ (hi p)
  let L (p : ↥S) := (readout (a p) (r p)).toContinuousLinearMap
  obtain ⟨d,hd'⟩ := Finite.bddAbove_range (fun p : ↥S ↦ max (c p) ‖L p‖)
  let C := max 1 d
  refine ⟨fun p ↦ if hp : p ∈ S then a ⟨p,hp⟩ else 0,
    fun p ↦ if hp : p ∈ S then b ⟨p,hp⟩ else 0,C,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro p hp
    simp only [dite_eq_left hp]; exact ha ⟨p,hp⟩
  filter_upwards [eventually_all.mpr h] with t ht p hp w hw
  let j : ↥S := ⟨p,hp⟩
  have hb : max (c j) ‖L j‖ ≤ C := (hd' (Set.mem_range_self j)).trans (le_max_right _ _)
  simp only [dite_eq_left hp]
  exact ⟨(ht j w hw).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb) (norm_nonneg _)),
    ((L j).le_opNorm w).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hb) (norm_nonneg _))⟩

end Higgs.Plucker.Transverse

open Higgs.Plucker.BaseGauge
/-! ## The logarithmic part of an arbitrary joint primary splitting

The full gauge descends, but need not be moderate. The logarithmic part is
moderate, but need not descend. Projecting onto a single joint block relates
these two different corrections by one scalar of known order.
-/
namespace Higgs.Plucker.GeneralSNC
open SelectedFrame.Restriction.BoxMarking
attribute [local instance] charsFintype
variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {T : Fin n → Module.End ℂ B} (hc : ∀ i j, Commute (T i) (T j))
  (hu : ∀ χ : Character T, ∀ i, ‖χ.val i‖ = 1) (A : Finset (Fin n))

/-- Keep the nilpotent exponential on each joint block and discard just the
real powers. This is a choice on the principal branch, not a descended frame. -/
def logPart (t : Cn n) : B ≃ₗ[ℂ] B :=
  (assemble hc).symm.trans ((LinearEquiv.piCongrRight (fun χ : Character T ↦
    gauge A (fun i ↦ unip_nil hc χ i (char_ne hu χ i)) (logBranch A t))).trans (assemble hc))

theorem component_logPart (χ : Character T) (t : Cn n) (v : B) :
    component hc χ (logPart hc hu A t v) =
      gauge A (fun i ↦ unip_nil hc χ i (char_ne hu χ i)) (logBranch A t) (component hc χ v) := by
  change (assemble hc).symm (logPart hc hu A t v) χ = _
  rw [logPart,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem component_logPart_symm (χ : Character T) (t : Cn n) (v : B) :
    component hc χ ((logPart hc hu A t).symm v) =
      (gauge A (fun i ↦ unip_nil hc χ i (char_ne hu χ i)) (logBranch A t)).symm (component hc χ v) := by
  rw [LinearEquiv.eq_symm_apply,← component_logPart hc hu,LinearEquiv.apply_symm_apply]

/-- A single fixed polynomial degree works in both directions and on every
block; no orthogonality with respect to the ambient norm is used. -/
theorem moderate_logPart (ρ : ℝ) : Moderate A ρ (logPart hc hu A) := by
  choose C k hC hb using fun χ : Character T ↦ gaugeBound_logs (unip hc χ) A
  let N := Finset.univ.sup k
  let D := ∑ χ, C χ * ‖component hc χ‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun χ _ ↦ mul_nonneg (hC χ).le (norm_nonneg (component hc χ))
  refine ⟨D+1,N,by positivity,Eventually.of_forall fun t v ↦ ?_⟩
  have hlog := one_le_logs A t
  have aux (w : B) (h : ∀ χ, ‖component hc χ w‖ ≤
      gaugeBound (unip hc χ) t A.toList * ‖component hc χ v‖) :
      ‖w‖ ≤ (D+1) * logs A t ^ N * ‖v‖ := by
    have h0 := zero_le_one.trans hlog
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (lt_add_one D).le (pow_nonneg h0 N)) (norm_nonneg v))
    calc
      ‖w‖ = ‖∑ χ : Character T, (component hc χ w : B)‖ := congrArg norm (sum_components hc w).symm
      _ ≤ _ := norm_sum_le _ _
      _ ≤ D * logs A t ^ N * ‖v‖ := by
        unfold D
        rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_le_sum fun χ hχ ↦ ?_
        rw [Submodule.norm_coe,mul_right_comm (C χ),mul_assoc (C χ * _)]
        exact (h χ).trans (mul_le_mul ((hb χ t).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (Finset.le_sup (f := k) hχ)) (hC χ).le))
          ((component hc χ).le_opNorm v) (norm_nonneg _) (mul_nonneg (hC χ).le (pow_nonneg h0 N)))
  constructor
  · apply aux; intro χ; rw [component_logPart]; exact (gauge_bound _ A t _).1
  · apply aux; intro χ; rw [component_logPart_symm]; exact (gauge_bound _ A t _).2

theorem component_untwist (χ : Character T) (t : Cn n) (v : B) :
    component hc χ ((logPart hc hu A t).symm v) = scalar A χ.val (logBranch A t) •
      component hc χ ((fullGauge hc hu A (logBranch A t)).symm v) := by
  rw [component_logPart_symm,LinearEquiv.symm_apply_eq,map_smul,← blockGauge_apply hc hu,
    ← component_gauge hc hu,LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℂ B] in
theorem scalar_eq_twist {ρ : ℝ} {t : Cn n} (ht : t ∈ sncBox A ρ) (x : Fin n → ℂ) :
    scalar A x (logBranch A t) = twist A (fun i ↦ -weight (x i)) t := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Complex.cpow_def_of_ne_zero ((ht i).2 hi),logBranch,ite_eq_left hi,neg_neg,neg_mul_neg,mul_comm]

/-- Each test row uses one character, but the rows taken together separate
the whole space. In particular the limiting steps need not split into blocks. -/
theorem untwisting_rows (ρ : ℝ) (x : B) (hx : x ≠ 0) :
    ∃ (L : B →ₗ[ℂ] ℂ) (α : Fin n → ℝ), (∀ t ∈ sncBox A ρ, ∀ v,
      L ((logPart hc hu A t).symm v) = twist A α t * L ((fullGauge hc hu A (logBranch A t)).symm v)) ∧
      L x ≠ 0 := by
  have hχ : ∃ χ, component hc χ x ≠ 0 := by
    by_contra! hall
    exact hx (by simpa [hall] using (sum_components hc x).symm)
  obtain ⟨χ,hχ⟩ := hχ
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hχ)
  refine ⟨f.toLinearMap.comp (component hc χ).toLinearMap,fun i ↦ -weight (χ.val i),?_,?_⟩
  · intro t ht v
    change f (component hc χ _) = _ * f (component hc χ _)
    rw [component_untwist,scalar_eq_twist A ht,map_smul,smul_eq_mul]
  · change f (component hc χ x) ≠ 0
    rw [hf]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hχ)

end Higgs.Plucker.GeneralSNC

/-! ## Removing fractional powers before applying the normal-disc theorem

If a normalized column is read in block `y`, its component in block `x`
has a factor of weight `weight x - weight y` in each normal direction.
Round each negative difference up by *one*, moving the corresponding
integer pole into the single-valued analytic part. The resulting fractional
part has a limit and its inverse costs strictly less than a first pole.
-/
namespace Higgs.Plucker.GeneralSNC
open Transverse Metric
variable {n : ℕ} {A : Finset (Fin n)}

theorem eventually_normal_slices {P : Cn n → Prop}
    (h : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), P t) :
    ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ i ∈ A,
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), P (Function.update t i z) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.eventually_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)]
    with t ht ht' i _
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)]
    with z hz hz'
  apply hb
  · rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr.le] at ht' ⊢
    rw [mem_closedBall,dist_zero_right] at hz'
    intro j
    by_cases hj : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne hj]; exact ht' j
  · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    by_cases he : j = i
    · subst j; rw [Function.update_self]; exact hz
    · rw [Function.update_of_ne he]; exact Finset.prod_ne_zero_iff.mp ht j hj

/-- Fractional part of the difference, in `[0,1)`. -/
def gap (x y : ℂ) : ℝ :=
  weight x - weight y + if weight x < weight y then 1 else 0

theorem gap_spec (x y : ℂ) : 0 ≤ gap x y ∧ gap x y < 1 ∧
    (weight x ≠ weight y → 0 < gap x y) := by
  have hx := weight_range x
  have hy := weight_range y
  simp only [Set.mem_Ico] at hx hy
  unfold gap
  split_ifs with h
  · exact ⟨by linarith,by linarith,fun _ ↦ by linarith⟩
  · exact ⟨by linarith,by linarith,fun hn ↦ by linarith [lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)]⟩

private def clearing (A : Finset (Fin n)) (x y : Fin n → ℂ) (t : Cn n) : ℂ :=
  ∏ i ∈ A, if weight (x i) < weight (y i) then t i else 1

private def ratio (A : Finset (Fin n)) (x y : Fin n → ℂ) (t : Cn n) : ℂ :=
  scalar A x (logBranch A t) / scalar A y (logBranch A t)

private theorem norm_cleared (x y : Fin n → ℂ) {t : Cn n} (ht : t ∈ regularAxes A) :
    ‖ratio A x y t * clearing A x y t‖ = ∏ i ∈ A, ‖t i‖ ^ gap (x i) (y i) := by
  have he := Finset.prod_ne_zero_iff.mp ht
  rw [norm_mul,ratio,norm_div,scalar_norm x he,scalar_norm y he,mass,mass,clearing,
    norm_prod,← Finset.prod_div_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hp := norm_pos_iff.mpr (he i hi)
  rw [gap,Real.rpow_add hp,Real.rpow_sub hp]
  split_ifs <;> simp

private theorem cleared_tendsto (A : Finset (Fin n)) (x y : Fin n → ℂ) :
    ∃ c : ℂ, Tendsto (fun t ↦ ratio A x y t * clearing A x y t)
      (𝓝[regularAxes A] (0 : Cn n)) (𝓝 c) := by
  by_cases he : ∀ i ∈ A, weight (x i) = weight (y i)
  · refine ⟨1,tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)⟩
    have hs : scalar A x (logBranch A t) = scalar A y (logBranch A t) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [he i hi]
    have hc : clearing A x y t = 1 := Finset.prod_eq_one fun i hi ↦ by simp [he i hi]
    change (1 : ℂ) = ratio A x y t * clearing A x y t
    rw [ratio,hs,div_self (scalar_ne _ _ _),hc,one_mul]
  · push Not at he
    obtain ⟨i,hi,hi'⟩ := he
    refine ⟨0,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    let F (t : Cn n) := ∏ j ∈ A, ‖t j‖ ^ gap (x j) (y j)
    have hF : Continuous F := continuous_finsetProd _ fun j _ ↦
      (Real.continuous_rpow_const (gap_spec (x j) (y j)).1).comp (continuous_apply j).norm
    have hz : F 0 = 0 := Finset.prod_eq_zero hi (by
      rw [Pi.zero_apply,norm_zero,Real.zero_rpow ((gap_spec _ _).2.2 hi').ne'])
    rw [← hz]
    apply (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (norm_cleared x y ht).symm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Only separate estimates are required. In particular, there is no
assertion of a uniform inverse on approach to a crossing. -/
private theorem fractional_limit (x y : Fin n → ℂ) {f : Cn n → W}
    (ha : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ f t)
    (hs : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ i ∈ A,
      Tendsto (fun z : ℂ ↦ ‖z‖ ^ (1-gap (x i) (y i)) *
        ‖ratio A x y (Function.update t i z) • f (Function.update t i z)‖) (𝓝[≠] 0) (𝓝 0)) :
    ∃ w, Tendsto (fun t ↦ ratio A x y t • f t) (𝓝[regularAxes A] (0 : Cn n)) (𝓝 w) := by
  let g (t : Cn n) := (clearing A x y t)⁻¹ • f t
  have hn {t : Cn n} (ht : t ∈ regularAxes A) : clearing A x y t ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    split_ifs
    · exact Finset.prod_ne_zero_iff.mp ht i hi
    · exact one_ne_zero
  have he {t : Cn n} (ht : t ∈ regularAxes A) :
      (ratio A x y t * clearing A x y t) • g t = ratio A x y t • f t := by
    unfold g
    rw [mul_smul,smul_inv_smul₀ (hn ht)]
  have hag : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ g t := by
    filter_upwards [ha,self_mem_nhdsWithin] with t ht ht'
    have hc : AnalyticAt ℂ (clearing A x y) t := by
      apply Finset.analyticAt_fun_prod
      intro i _
      by_cases hi : weight (x i) < weight (y i)
      · simp only [ite_eq_left hi]; exact analyticAt_pi_iff.mp analyticAt_id i
      · simp only [ite_eq_right hi]; exact analyticAt_const
    exact (hc.inv (hn ht')).fun_smul ht
  have hs' : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ i ∈ A, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖g (Function.update t i z)‖ ≤ δ := by
    filter_upwards [hs,self_mem_nhdsWithin] with t ht ht' i hi δ hδ
    let D := ∏ j ∈ A.erase i, ‖t j‖ ^ gap (x j) (y j)
    have hp : 0 < D := Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp ht' j (Finset.mem_erase.mp hj).2)) _
    filter_upwards [(ht i hi).eventually (gt_mem_nhds (mul_pos hδ hp)),self_mem_nhdsWithin] with z hz hz'
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz'
    have hu : Function.update t i z ∈ regularAxes A := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      by_cases hj' : j = i
      · subst j; rw [Function.update_self]; exact hz'
      · rw [Function.update_of_ne hj']; exact Finset.prod_ne_zero_iff.mp ht' j hj
    have hm : (∏ j ∈ A, ‖Function.update t i z j‖ ^ gap (x j) (y j)) =
        ‖z‖ ^ gap (x i) (y i) * D := by
      rw [← Finset.mul_prod_erase _ _ hi,Function.update_self]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
    rw [← he hu,norm_smul,norm_cleared x y hu,hm,← mul_assoc,← mul_assoc,
      ← Real.rpow_add hz0,sub_add_cancel,Real.rpow_one,mul_right_comm] at hz
    exact (le_of_mul_le_mul_right hz.le hp)
  obtain ⟨C,_,hb⟩ := bounded_of_axis_littleO hag hs'
  let := FiniteDimensional.complete ℂ W
  obtain ⟨u,hu,hug⟩ := Deng.removable_snc_of_rpow (s := A) hag (ε := 0) (C := C) zero_lt_one
    (by simpa only [neg_zero,Real.rpow_zero,mul_one] using hb)
  obtain ⟨c,hc⟩ := cleared_tendsto A x y
  refine ⟨c • u 0,(hc.smul (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩
  filter_upwards [hug,self_mem_nhdsWithin] with t ht ht'
  rw [ht,he ht']

attribute [local instance] charsFintype
variable {T : Fin n → Module.End ℂ W} (hc : ∀ i j, Commute (T i) (T j))
    (hu : ∀ χ : Character T, ∀ i, ‖χ.val i‖ = 1) {d : ℕ}
    (ψ : Fin d → Character T) (ℓ : ∀ j, block T (ψ j) →ₗ[ℂ] ℂ)

/-- One block per row. Repetitions are allowed, as are irrational weights. -/
def blockReadout : W →ₗ[ℂ] (Fin d → ℂ) :=
  LinearMap.pi fun j ↦ (ℓ j).comp (component hc (ψ j)).toLinearMap

/-- No limits of subspaces are postulated. Injectivity is on the punctured
open set. On each separate normal disc test only the `d` right hand sides
of the fixed readout, one component at a time. The radius may depend on all
the other coordinates, the two block labels and the tolerance. -/
def BlockDiscTest (A : Finset (Fin n)) (U : Cn n → Submodule ℂ W) : Prop :=
  (∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ U t, blockReadout hc ψ ℓ v = 0 → v = 0) ∧
    ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ i ∈ A, ∀ j : Fin d, ∀ χ : Character T,
      ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v ∈ U (Function.update t i z),
        blockReadout hc ψ ℓ v = Pi.basisFun ℂ (Fin d) j →
        ‖z‖ ^ (1-gap (χ.val i) ((ψ j).val i)) * ‖component hc χ v‖ ≤ δ

private def reweight (A : Finset (Fin n)) (t : Cn n) : W ≃ₗ[ℂ] W :=
  (fullGauge hc hu A (logBranch A t)).trans (logPart hc hu A t).symm

private theorem component_reweight (χ : Character T) (t : Cn n) (v : W) :
    component hc χ (reweight hc hu A t v) = scalar A χ.val (logBranch A t) • component hc χ v := by
  rw [reweight,LinearEquiv.trans_apply,component_untwist,LinearEquiv.symm_apply_apply]

private theorem blockReadout_reweight (t : Cn n) (v : W) (j : Fin d) :
    blockReadout hc ψ ℓ (reweight hc hu A t v) j =
      scalar A (ψ j).val (logBranch A t) * blockReadout hc ψ ℓ v j := by
  change ℓ j (component hc (ψ j) _) = _ * ℓ j (component hc (ψ j) _)
  rw [component_reweight,map_smul,smul_eq_mul]

private theorem normalized_limit {U : Cn n → Submodule ℂ W} (hs : BlockDiscTest hc ψ ℓ A U)
    (j : Fin d) {u f : Cn n → W} (ha : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ f t)
    (he : ∀ t, u t = (scalar A (ψ j).val (logBranch A t))⁻¹ • reweight hc hu A t (f t))
    (hn : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), u t ∈ U t ∧
      blockReadout hc ψ ℓ (u t) = Pi.basisFun ℂ (Fin d) j) :
    ∃ v, Tendsto u (𝓝[regularAxes A] (0 : Cn n)) (𝓝 v) := by
  have hh (χ : Character T) : ∃ v, Tendsto (fun t ↦ component hc χ (u t))
      (𝓝[regularAxes A] (0 : Cn n)) (𝓝 v) := by
    have hχ (t) : component hc χ (u t) =
        ratio A χ.val (ψ j).val t • component hc χ (f t) := by
      rw [he,map_smul,component_reweight,smul_smul,ratio,div_eq_mul_inv,mul_comm]
    simp_rw [hχ]
    apply fractional_limit χ.val (ψ j).val (f := fun t ↦ component hc χ (f t))
    · exact ha.mono fun t ht ↦ ((component hc χ).analyticAt _).comp ht
    filter_upwards [hs.2,eventually_normal_slices hn] with t ht ht' i hi
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact Eventually.of_forall fun _ ↦ hb.trans_le (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    · intro δ hδ
      filter_upwards [ht i hi j χ _ (half_pos hδ),ht' i hi] with z hz hz'
      rw [← hχ]
      exact (hz _ hz'.1 hz'.2).trans_lt (half_lt_self hδ)
  choose v hv using hh
  refine ⟨∑ χ, (v χ : W),?_⟩
  have ht := tendsto_finsetSum (f := fun χ t ↦ (component hc χ (u t) : W))
    (a := fun χ ↦ (v χ : W)) Finset.univ (fun χ _ ↦ continuous_subtype_val.continuousAt.tendsto.comp (hv χ))
  exact ht.congr' (Eventually.of_forall fun t ↦ sum_components hc (u t))

/-- Exact rank at the crossing from separate normal tests. The analytic
columns are needed only for `E`, in the *full* gauge; the tests and the
conclusion concern `U`, in the *logarithmic* gauge. -/
theorem finrank_of_blockDiscTest {E U : Cn n → Submodule ℂ W}
    (ha : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d t)
    (he : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E t,
      (logPart hc hu A t).symm (fullGauge hc hu A (logBranch A t) v) ∈ U t)
    (hs : BlockDiscTest hc ψ ℓ A U) :
    finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) U) = d := by
  let L := blockReadout hc ψ ℓ
  have hi : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E t, L v = 0 → v = 0 := by
    filter_upwards [he,hs.1] with t ht ht' v hv h0
    apply (reweight hc hu A t).map_eq_zero_iff.mp
    apply ht' (reweight hc hu A t v) (ht v hv)
    funext j
    rw [blockReadout_reweight,show blockReadout hc ψ ℓ v = 0 from h0,Pi.zero_apply,mul_zero]
  choose f hf hL using fun j ↦ punctured_readout L ha hi (Pi.basisFun ℂ (Fin d) j)
  let u (t : Cn n) (j : Fin d) := (scalar A (ψ j).val (logBranch A t))⁻¹ •
    reweight hc hu A t (f j t)
  have hn : ∀ᶠ t in 𝓝[regularAxes A] (0 : Cn n), ∀ j, u t j ∈ U t ∧ L (u t j) = Pi.basisFun ℂ (Fin d) j := by
    filter_upwards [he,eventually_all.mpr hL] with t ht ht' j
    refine ⟨(U t).smul_mem _ (ht _ (ht' j).1),?_⟩
    funext k
    simp only [u,L,map_smul,Pi.smul_apply,smul_eq_mul,blockReadout_reweight]
    rw [show blockReadout hc ψ ℓ (f j t) = _ from (ht' j).2,Pi.basisFun_apply,Pi.single_apply]
    split_ifs with hk
    · subst k; rw [mul_one,inv_mul_cancel₀ (scalar_ne _ _ _)]
    · rw [mul_zero,mul_zero]
  choose v hv using fun j ↦ normalized_limit hc hu ψ ℓ hs j (u := fun t ↦ u t j) (hf j)
    (fun _ ↦ rfl) (hn.mono fun _ h ↦ h j)
  let : (𝓝[regularAxes A] (0 : Cn n)).NeBot := offAxes_neBot A _
  exact finrank_limitSpan_of_normalized L (u := u) (v := v) (tendsto_pi_nhds.mpr hv) hs.1 hn

end Higgs.Plucker.GeneralSNC

attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open GriffithsPatch
attribute [local instance] discreteGL discreteGL_spec SelectedFrame.Restriction.top
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 240000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
    {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
open Higgs.Plucker.Transverse
namespace BoxMarking
variable {r h a} (m : r.BoxMarking h a φ A ρ s) (g : Cn n → B ≃ₗ[ℂ] B)

def correctedStep (p : ℤ) (t : Cn n) : Submodule ℂ B :=
  ((m.q (logBranch A t)).fil p).map (g t).symm.toLinearMap

/-- On a plateau of the filtration the corrected steps agree on the entire
punctured box, not just at the reference flag. -/
theorem correctedStep_eq {p q : ℤ} (hpq : m.rankAtCenter p = m.rankAtCenter q)
    {t : Cn n} (ht : t ∈ sncBox A ρ) : m.correctedStep g p t = m.correctedStep g q t := by
  have he : stepRank (m.q (logBranch A t)) p = stepRank (m.q (logBranch A t)) q :=
    (m.rank_eq ht p).trans (hpq.trans (m.rank_eq ht q).symm)
  have hf : (m.q (logBranch A t)).fil p = (m.q (logBranch A t)).fil q := by
    rcases le_total p q with hl|hl
    · exact (Submodule.eq_of_le_of_finrank_eq ((m.q _).pos.anti hl) he.symm).symm
    · exact Submodule.eq_of_le_of_finrank_eq ((m.q _).pos.anti hl) he
  unfold correctedStep
  rw [hf]

/-- On the punctured locus the reference ranks need not be supplied. The
principal logarithm in the definition of `correctedStep` need not be analytic. -/
theorem hasColumns_of_logGauge (k : Cn n → B ≃ₗ[ℂ] B)
    (ha : ∀ {t : Cn n}, t ∈ sncBox A ρ → ∀ v : Cn n → B, AnalyticAt ℂ v t →
      AnalyticAt ℂ (fun w ↦ (k (boxBranch A t w)).symm (v w)) t)
    (hd : ∀ z ∈ logBox A ρ, (k (logBranch A (logProjection A z))).trans
        (r.markingToFibre a (m.σ (logBranch A (logProjection A z)))) =
      (k z).trans (r.markingToFibre a (m.σ z)))
    (p : ℤ) {t : Cn n} (ht : t ∈ sncBox A ρ) :
    HasColumns (m.correctedStep (fun w ↦ k (logBranch A w)) p) (m.rankAtCenter p) t := by
  have hb (w : Cn n) (hw : w ∈ sncBox A ρ) : boxBranch A t w ∈ logBox A ρ := by
    rw [← preimage_sncBox (m.hs.trans m.hsρ),Set.mem_preimage,boxBranch_proj ht hw]; exact hw
  have he : boxBranch A t t = logBranch A t := by
    funext i
    by_cases hi : i ∈ A
    · simp [boxBranch,logBranch,branch,hi,(ht i).2 hi]
    · simp [boxBranch,logBranch,hi]
  refine r.hasColumns_of_marked_branch h a (Q := m.q) (q := fun w ↦ m.q (logBranch A w))
    (σ := m.σ) (τ := fun w ↦ m.σ (logBranch A w)) (z := boxBranch A t) (p := p)
    (g := fun w ↦ k (boxBranch A t w)) (k := fun w ↦ k (logBranch A w)) (boxBranch_analytic ht)
    (m.horiz _ (hb t ht)) (by rw [he]; exact m.rank_eq ht p) (ha ht) ?_
  filter_upwards [(sncBox_open A).eventually_mem ht] with w hw
  refine ⟨?_,m.fil _ (hb w hw),m.fil _ (logBranch_mem hw),?_⟩
  · rw [m.proj _ (hb w hw),m.proj _ (logBranch_mem hw),boxBranch_proj ht hw,logProjection_branch hw]
  · have hdown := hd _ (hb w hw)
    rw [boxBranch_proj ht hw] at hdown
    exact hdown.symm

theorem hasColumns_gauge (hu : ∀ i, IsNilpotent (m.transition i - 1))
    (p : ℤ) {t : Cn n} (ht : t ∈ sncBox A ρ) :
    HasColumns (m.correctedStep (fun w ↦ gauge A hu (logBranch A w)) p) (m.rankAtCenter p) t :=
  m.hasColumns_of_logGauge (gauge A hu)
    (fun ht _ hv ↦ (gauge_analytic hu A (boxBranch_analytic ht) hv).2)
    (fun _ hz ↦ m.frame_down hu hz) p ht

/-- One projection per *distinct* nontrivial rank. Neither a limiting flag nor
an analytic frame is part of the test. The exponent and rows can vary by rank. -/
def SubpoleReadouts : Prop :=
  ∀ d ∈ (r.markedModel h a m.u).steps.image m.rankAtCenter, 0 < d → d < finrank ℂ B →
    ∃ (p : ℤ) (L : B →ₗ[ℂ] (Fin d → ℂ)) (ε C : ℝ), m.rankAtCenter p = d ∧ ε < 1 ∧
      ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ w ∈ m.correctedStep g p t,
        ‖w‖ ≤ C * ‖∏ i ∈ A, t i‖ ^ (-ε) * ‖L w‖

/-- Only one representative of each distinct nonzero proper rank matters.
It need not even lie in the specified finite list of steps. -/
theorem limitRank_of_distinct
    (hs : ∀ d ∈ (r.markedModel h a m.u).steps.image m.rankAtCenter, 0 < d → d < finrank ℂ B →
      ∃ p : ℤ, m.rankAtCenter p = d ∧
        finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) (m.correctedStep g p)) ≤ d) :
    m.LimitRank g := by
  intro p hp
  change finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) (m.correctedStep g p)) ≤ m.rankAtCenter p
  by_cases hz : m.rankAtCenter p = 0
  · have hbot : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), m.correctedStep g p t = ⊥ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have he : (m.q (logBranch A t)).fil p = ⊥ := Submodule.finrank_eq_zero.mp ((m.rank_eq ht p).trans hz)
      rw [correctedStep,he,Submodule.map_bot]
    rw [limitSpan_eq_bot_of_eventually hbot]
    simp
  by_cases hf : m.rankAtCenter p < finrank ℂ B
  · obtain ⟨q,hq,hb⟩ := hs _ (Finset.mem_image_of_mem _ hp) (Nat.pos_of_ne_zero hz) hf
    have he : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), m.correctedStep g p t ≤ m.correctedStep g q t := by
      filter_upwards [self_mem_nhdsWithin] with t ht using (m.correctedStep_eq g hq.symm ht).le
    exact (Submodule.finrank_mono (limitSpan_mono_eventually he)).trans hb
  · exact (Submodule.finrank_le _).trans (le_of_not_gt hf)

theorem limitRank_of_subpole
    (hc : ∀ p, ∀ t ∈ sncBox A ρ, HasColumns (m.correctedStep g p) (m.rankAtCenter p) t)
    (hs : m.SubpoleReadouts g) : m.LimitRank g := by
  apply m.limitRank_of_distinct g
  intro d hd h0 hf
  obtain ⟨q,L,ε,C,hq,hε,hb⟩ := hs d hd h0 hf
  refine ⟨q,hq,(finrank_limitSpan_of_subpole (m.hs.trans m.hsρ) L ?_ hε hb).le⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← hq]
  exact hc q t ht

theorem limitRank_gauge_of_subpole (hu : ∀ i, IsNilpotent (m.transition i - 1))
    (hs : m.SubpoleReadouts (fun t ↦ gauge A hu (logBranch A t))) :
    m.LimitRank (fun t ↦ gauge A hu (logBranch A t)) :=
  m.limitRank_of_subpole _ (fun p _ ht ↦ m.hasColumns_gauge hu p ht) hs

/-! ## Real weights and descent of the normalized determinants -/
open Higgs.Plucker.GeneralSNC

/-- The *full* multi-character gauge is the one that supplies analytic reads. -/
theorem analyticRead_fullGauge :
    m.AnalyticRead (fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t)) := by
  intro t ht
  let U := {w | w ∈ sncBox A ρ ∧ AnalyticAt ℂ (boxBranch A t) w}
  have hU : U ∈ 𝓝 t := inter_mem ((sncBox_open A).mem_nhds ht) (boxBranch_analytic ht).eventually_analyticAt
  have hb (w : Cn n) (hw : w ∈ U) : boxBranch A t w ∈ logBox A ρ := by
    rw [← preimage_sncBox (m.hs.trans m.hsρ),Set.mem_preimage,boxBranch_proj ht hw.1]; exact hw.1
  have hτ : ContinuousOn (m.σ ∘ boxBranch A t) U := m.cont.comp
    (fun _ hw ↦ hw.2.continuousAt.continuousWithinAt) hb
  have hc (w) (hw : w ∈ U) : r.v ((m.σ ∘ boxBranch A t) w) = φ w := by
    rw [Function.comp_apply,m.proj _ (hb w hw),boxBranch_proj ht hw.1]
  exact ⟨U,_,hU,hτ,hc,fun v ↦ (m.generalFrame_analytic ht hU hτ hc (analyticAt_const (v := v))).2⟩

theorem hasColumns_fullGauge (p : ℤ) {t : Cn n} (ht : t ∈ sncBox A ρ) :
    HasColumns (m.correctedStep (fun w ↦ fullGauge m.commute m.character_unit A (logBranch A w)) p)
      (m.rankAtCenter p) t :=
  m.hasColumns_of_logGauge (fullGauge m.commute m.character_unit A)
    (fun ht _ hv ↦ (fullGauge_analytic m.commute m.character_unit A (boxBranch_analytic ht) hv).2)
    (fun _ hz ↦ m.generalFrame_down hz) p ht

/-- This is for the full, potentially non-moderate, gauge. It is not a
claim that forgetting the different block weights preserves limit spans. -/
theorem limitRank_fullGauge_of_subpole
    (hs : m.SubpoleReadouts (fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t))) :
    m.LimitRank (fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t)) :=
  m.limitRank_of_subpole _ (fun p _ ht ↦ m.hasColumns_fullGauge p ht) hs

/-- The remaining numerical test on the actual marked filtration for general
monodromy. Neither holomorphy on the principal branch nor a limiting flag is
part of this condition. -/
def NormalBlockReadouts : Prop :=
  ∀ d ∈ (r.markedModel h a m.u).steps.image m.rankAtCenter, 0 < d → d < finrank ℂ B →
    ∃ (p : ℤ) (ψ : Fin d → Character m.transition)
      (ℓ : ∀ j, block m.transition (ψ j) →ₗ[ℂ] ℂ), m.rankAtCenter p = d ∧
      BlockDiscTest m.commute ψ ℓ A (m.correctedStep (logPart m.commute m.character_unit A) p)

/-- The descent identity and the analytic columns are consequences of the
actual marking. Only the separate scalar-order tests enter from outside. -/
theorem limitRank_logPart_of_normalBlockReadouts (hs : m.NormalBlockReadouts) :
    m.LimitRank (logPart m.commute m.character_unit A) := by
  apply m.limitRank_of_distinct
  intro d hd h0 hf
  obtain ⟨p,ψ,ℓ,hp,ht⟩ := hs d hd h0 hf
  refine ⟨p,hp,?_⟩
  have hne := snc_nhds_eq_regular A (m.hs.trans m.hsρ)
  rw [hne]
  let E := m.correctedStep (fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t)) p
  apply le_of_eq
  refine finrank_of_blockDiscTest m.commute m.character_unit ψ ℓ (E := E) ?_ ?_ ht
  · rw [← hne,← hp]
    filter_upwards [self_mem_nhdsWithin] with t hx using m.hasColumns_fullGauge p hx
  · apply Eventually.of_forall
    rintro t _ ⟨v,hv,rfl⟩
    refine ⟨v,hv,?_⟩
    simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

private theorem scaled_pivot {N : Model B} (Q : Flag N) (rows : ℤ → ℕ → B →ₗ[ℂ] ℂ)
    (α : ℤ → ℕ → Fin n → ℝ) {t : Cn n} (ht : t ∈ sncBox A ρ) (u f : B ≃ₗ[ℂ] B)
    (he : ∀ p ∈ N.steps, ∀ j v, rows p j (u v) = twist A (α p j) t * rows p j (f v))
    {K : ℝ} (hb : Transverse.scalar rows Q Q u ≠ 0 ∧ Transverse.length rows Q Q u ≤ K ∧
      (Transverse.length rows Q Q u)⁻¹ ≤ K) :
    let δ := ∑ p ∈ N.steps, ∑ i : Fin (stepRank Q p), α p i.val
    Transverse.scalar rows Q Q f ≠ 0 ∧
      Transverse.length rows Q Q f ≤ monomial A (-δ) t * K ∧
      (Transverse.length rows Q Q f)⁻¹ ≤ monomial A δ t * K := by
  let w := ∏ p ∈ N.steps, ∏ i : Fin (stepRank Q p), twist A (α p i.val) t
  have hw := norm_twists ht (d := stepRank Q) N.steps (fun p i ↦ α p i.val)
  have hn : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ monomial_pos ht _)
  have hm : (∏ p ∈ N.steps, (readMatrix rows Q Q u p).det) =
      w * (∏ p ∈ N.steps, (readMatrix rows Q Q f p).det) := by
    unfold w
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    exact he p hp i.val _
  have hsc : Transverse.scalar rows Q Q f = w * Transverse.scalar rows Q Q u := by
    unfold Transverse.scalar
    rw [hm,mul_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hlen : Transverse.length rows Q Q f = ‖w‖ * Transverse.length rows Q Q u := by
    unfold Transverse.length
    rw [hsc,norm_mul,mul_assoc]
  dsimp only
  refine ⟨hsc.symm ▸ mul_ne_zero hn hb.1,?_,?_⟩
  · rw [hlen,← hw]
    exact mul_le_mul_of_nonneg_left hb.2.1 (norm_nonneg _)
  · rw [hlen,mul_inv,show ‖w‖ = _ from hw,monomial_neg,inv_inv]
    exact mul_le_mul_of_nonneg_left hb.2.2 (monomial_pos ht _).le

/-- A single limit-rank test for the moderate logarithmic part suffices even
when the marked operators have different, possibly irrational, weights.
Use one joint character per row, not one per step or one per flag. -/
theorem chartBound_of_logPartLimitRank (hφ : HolOn φ (sncBox A ρ))
    (hr : m.LimitRank (logPart m.commute m.character_unit A)) : ChartBound h φ A ρ := by
  let u := logPart m.commute m.character_unit A
  let f := fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t)
  let q := fun t ↦ m.q (logBranch A t)
  let P₀ (l : B →ₗ[ℂ] ℂ) (α : Fin n → ℝ) : Prop := ∀ t ∈ sncBox A ρ, ∀ v,
    l ((u t).symm v) = twist A α t * l ((f t).symm v)
  obtain ⟨rows,α,C,hC,he,hw⟩ := exists_uniform_separating_rows P₀ (by simp [P₀])
    (untwisting_rows m.commute m.character_unit A ρ) (U := m.correctedStep u) (r := m.rankAtCenter)
    (S := (r.markedModel h a m.u).steps) (l := 𝓝[sncBox A ρ] (0 : Cn n)) hr
  obtain ⟨D,k,hD,hd⟩ := hodge_logs m.horiz m.hs m.hsρ (moderate_logPart m.commute m.character_unit A ρ)
  let S := (r.markedModel h a m.u).steps
  let N := ∑ p ∈ S, m.rankAtCenter p
  let c := Real.sqrt (∏ p ∈ S, ((m.rankAtCenter p).factorial : ℝ))
  have hc : 0 < c := Real.sqrt_pos.mpr (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  let δ := ∑ p ∈ S, ∑ i : Fin (m.rankAtCenter p), α p i.val
  apply m.chartBound_of_pivot f rows hφ m.analyticRead_fullGauge (α := δ) (k := k*N)
    (mul_pos hc (pow_pos (mul_pos hC hD) N))
  filter_upwards [hw,hd,self_mem_nhdsWithin] with t ht hdt hx
  have hK := mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (one_le_logs A t)) k)
  have hb := scalar_bounds rows (u t).symm (q t).mem_hood (r := m.rankAtCenter)
    (fun p _ ↦ m.rank_eq hx p) hC hK (by
      intro v
      simpa only [u,LinearEquiv.apply_symm_apply] using hdt ((u t).symm v))
    (fun p hp v hv ↦ ht p hp _ ⟨v,hv,rfl⟩)
  have h' := scaled_pivot (q t) rows α hx (u t).symm (f t).symm
    (fun p hp j ↦ he p hp j t hx) hb
  dsimp only at h' ⊢
  rw [show stepRank (q t) = m.rankAtCenter from funext (m.rank_eq hx)] at h'
  rw [pow_mul,mul_left_comm (c * _) (monomial _ _ _),mul_left_comm (c * _) (monomial _ _ _),
    mul_assoc c,← mul_pow,mul_assoc C]
  exact h'

end BoxMarking

variable (W : WindowCompletion P.O)

/-- A punctured numerical test on one marked chart per boundary point implies
`BaseEstimate` for the actual Griffiths line on the original base. -/
theorem baseEstimate_of_unipotentSubpole
    (H : ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
      ∃ (D : BaseBox W y) (s : ℝ) (m : r.BoxMarking h a D.φ D.axes D.ρ s)
        (hu : m.UnipotentAxes), m.SubpoleReadouts (fun t ↦
          gauge D.axes (m.all_unipotent hu) (logBranch D.axes t))) : BaseEstimate h W := by
  apply r.baseEstimate_of_unipotentLimitRank h a W
  intro y hy
  obtain ⟨D,s,m,hu,hb⟩ := H y hy
  exact ⟨D,s,m,hu,m.limitRank_gauge_of_subpole _ hb⟩

open Higgs.Plucker.GeneralSNC

/-- The chart has arbitrary monodromy. Unit modulus of actual eigenvalues is
proved from horizontality, and the limiting subspaces need not be split. -/
theorem baseEstimate_of_logPartLimitRank
    (H : ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
      ∃ (D : BaseBox W y) (s : ℝ) (m : r.BoxMarking h a D.φ D.axes D.ρ s),
        m.LimitRank (logPart m.commute m.character_unit D.axes)) : BaseEstimate h W := by
  apply baseEstimate_of_chartBound h W
  intro y hy
  obtain ⟨D,s,m,hr⟩ := H y hy
  exact ⟨D,m.chartBound_of_logPartLimitRank D.hol hr⟩

/-- General spectrum, with only punctured injectivity and nonuniform
one-variable bounds in each distinct proper positive rank. -/
theorem baseEstimate_of_normalBlockReadouts
    (H : ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
      ∃ (D : BaseBox W y) (s : ℝ) (m : r.BoxMarking h a D.φ D.axes D.ρ s),
        m.NormalBlockReadouts) : BaseEstimate h W := by
  apply r.baseEstimate_of_logPartLimitRank h a W
  intro y hy
  obtain ⟨D,s,m,hs⟩ := H y hy
  exact ⟨D,s,m,m.limitRank_logPart_of_normalBlockReadouts hs⟩

include r a in
/-- In ambient dimension at most one even the limiting-rank test disappears. -/
theorem baseEstimate_of_finrank_le_one (hd : finrank ℂ B ≤ 1) : BaseEstimate h W := by
  apply r.baseEstimate_of_logPartLimitRank h a W
  intro y _
  obtain ⟨D⟩ := BaseBox.exists_box W y
  obtain ⟨m⟩ := r.boxMarking_nonempty h a D.hol (half_pos D.pos) (half_lt_self D.pos)
  refine ⟨D,_,m,m.limitRank_of_distinct _ ?_⟩
  intro d _ h0 hf
  omega

end SelectedFrame.Restriction
end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.Transverse.limitSpan_eq_of_normalized
#print axioms Positive.Active.Higgs.Plucker.Transverse.finrank_limitSpan_of_normalized
#print axioms Positive.Active.Higgs.Plucker.Transverse.finrank_limitSpan_of_subpole
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_separating_rows
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_uniform_separating_rows
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.moderate_logPart
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.untwisting_rows
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.gap_spec
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.finrank_of_blockDiscTest
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.correctedStep_eq
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.hasColumns_of_logGauge
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.hasColumns_gauge
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.limitRank_of_distinct
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.limitRank_of_subpole
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.limitRank_gauge_of_subpole
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.analyticRead_fullGauge
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.hasColumns_fullGauge
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.limitRank_fullGauge_of_subpole
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.limitRank_logPart_of_normalBlockReadouts
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.chartBound_of_logPartLimitRank
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_unipotentSubpole
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_logPartLimitRank
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_normalBlockReadouts
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_finrank_le_one
