import DengRankDisk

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
namespace Higgs.Plucker.RankCross
open Unipotent GeneralSNC RankDisk

/-! # Limiting rank at a crossing

On a joint primary block, all corrections in the other variables can be
absorbed into the input vector of the one-axis Schwarz window. No bound on
this new vector is needed. A shortest normal coordinate then controls the
*entire* polylogarithmic cost of the readout, even at unequal rates of approach.
-/

section Factor
variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {T : Fin n → Module.End ℂ B} {A : Finset (Fin n)} {i : Fin n}

/-- Freeze every factor except the one being sampled. The vector `v'` may
vary with all transverse coordinates, but not with the sample `w`. -/
theorem gauge_slice (hu : ∀ j, IsNilpotent (T j - 1)) (hc : ∀ j l, Commute (T j) (T l))
    (hi : i ∈ A) (z : Cn n) (v : B) :
    ∃ v' : B, ∀ w : ℂ, gauge A hu (Function.update z i w) v = correct (hu i) w v' := by
  have fixed (l : List (Fin n)) (hl : i ∉ l) (w : ℂ) :
      orderedGauge hu (Function.update z i w) l v = orderedGauge hu z l v := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hj : j ≠ i := fun e ↦ hl (List.mem_cons.mpr (.inl e.symm))
      have ht : i ∉ l := fun h ↦ hl (List.mem_cons.mpr (.inr h))
      simp only [orderedGauge,LinearEquiv.trans_apply,Function.update_of_ne hj,ih ht]
  have aux (l : List (Fin n)) (hl : l.Nodup) (hi : i ∈ l) :
      ∃ v' : B, ∀ w : ℂ, orderedGauge hu (Function.update z i w) l v = correct (hu i) w v' := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
      by_cases h : j = i
      · subst j
        exact ⟨orderedGauge hu z l v,fun w ↦ by
          rw [orderedGauge,LinearEquiv.trans_apply,Function.update_self,fixed l hj]⟩
      obtain ⟨u,he⟩ := ih hl ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
      refine ⟨correct (hu j) (z j) u,fun w ↦ ?_⟩
      rw [orderedGauge,LinearEquiv.trans_apply,Function.update_of_ne h,he]
      have hcomm : Commute ((correct (hu j) (z j)).toLinearMap : Module.End ℂ B) (T i) :=
        LinearMap.ext fun x ↦ correct_comm (hc i j) (hu j) (z j) x
      exact (correct_comm hcomm (hu i) w u).symm
  exact aux A.toList A.nodup_toList (Finset.mem_toList.mpr hi)

variable [FiniteDimensional ℂ B]

theorem logPart_joint (hc : ∀ j l, Commute (T j) (T l))
    (hu : ∀ χ : Character T, ∀ j, ‖χ.val j‖ = 1) (χ : Character T)
    (A : Finset (Fin n)) (t : Cn n) (v : block T χ) :
    logPart hc hu A t v.val =
      (gauge A (fun j ↦ unip_nil hc χ j (char_ne hu χ j)) (logBranch A t) v : B) := by
  apply (assemble hc).symm.injective
  rw [split_single hc χ]
  funext ψ
  change component hc ψ (logPart hc hu A t v.val) = _
  rw [component_logPart]
  have hv : component hc ψ v.val = (Pi.single χ v : Pieces T) ψ := congrFun (split_single hc χ v) ψ
  rw [hv]
  by_cases h : ψ = χ
  · subst ψ; rw [Pi.single_eq_same,Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne h]
end Factor

section Annulus
open Transverse BaseGauge
open private widths angle annulus_log solve_circle from DengRankDisk
variable {n d : ℕ} {A : Finset (Fin n)} {i : Fin n} {ρ : ℝ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- At a minimum-radius axis a single depth majorizes the product over all axes. -/
theorem logs_minimum {y : Cn n} (hr : 0 < ‖y i‖) (hs : ∀ j, ‖y j‖ ≤ 1)
    (hm : ∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) :
    logs A y ≤ (1 + |(-Real.log ‖y i‖)|)^A.card := by
  rw [abs_neg,← Finset.prod_const]
  unfold logs
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j hj ↦ ?_)
  rw [abs_of_nonpos (Real.log_nonpos (norm_nonneg _) (hs j)),
    abs_of_nonpos (Real.log_nonpos (norm_nonneg _) (hs i))]
  exact add_le_add_right (neg_le_neg (Real.log_le_log hr (hm j hj))) _

/-- Convert the readouts with the full product of logarithms into analytic
annular lifts. Only the shortest axis moves; the constants may depend on its
index but are uniform in all the other degenerating coordinates. -/
theorem annular {E : Cn n → Submodule ℂ W} (hρ : 0 < ρ)
    (hc : ∀ y ∈ sncBox A ρ, HasColumns E d y)
    (hw : ∀ i ∈ A, ∃ (δ R₀ C : ℝ) (k : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ᶠ y in 𝓝[sncBox A ρ] (0 : Cn n),
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 → ∃ L : W →ₗ[ℂ] (Fin d → ℂ),
      ∀ z : ℂ, Function.update y i z ∈ sncBox A ρ →
        dist (-Complex.log z) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 * δ →
        ∀ u ∈ E (Function.update y i z), ∀ v, L u = L v →
          ‖u‖ ≤ 3 * (C * logs A y ^ k)^2 * ‖v‖) : AnnularLifts A E := by
  intro j hj ε hε
  obtain ⟨δ,R₀,C,k,hδ,hC,hw⟩ := hw j hj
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
    htop.eventually (widths (C := C) hδ hε (A.card*k) (-Real.log ρ) R₀)] with y hy hb hs hq hm v hv
  obtain ⟨q,hq,hK,hR,hout,hd⟩ := hq
  obtain ⟨L,hL⟩ := hy hR
  have hr := norm_pos_iff.mpr ((hb j).2 hj)
  let K := 3 * (C * logs A y ^ k)^2
  have hK' : K ≤ q * ε := by
    rw [pow_mul] at hK
    have hl : 0 ≤ logs A y := zero_le_one.trans (one_le_logs A y)
    apply le_trans _ hK
    unfold K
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

end Higgs.Plucker.RankCross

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

/-- The actual normal slice, with all tangential coordinates free. The tested
vector lies in a single primary block, but the filtration need not split. -/
theorem cross_block_projection (hi : i ∈ axes) (p : ℤ) (χ : Character m.transition) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ y ∈ sncBox axes ρ,
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 → ∀ z : ℂ,
      dist (-Complex.log z) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 * δ →
      ∀ u ∈ m.gauged p (Function.update y i z), u ∈ block m.transition χ →
        let A := m.q (logBranch axes y)
        let g := logPart m.commute m.character_unit axes y
        hodgeNorm A (g u) ≤ 3 * hodgeNorm A (A.P p (g u)) := by
  obtain ⟨δ,R₀,hδ,hR,hw⟩ := block_window m.commute m.character_unit χ i
    (r.markedModel h a m.u) p
  refine ⟨δ,R₀,hδ,hR,?_⟩
  intro y hy hx z hz u hu hχ
  let t (w : ℂ) := Function.update (logBranch axes y) i w
  have ht (w : ℂ) (h : -Real.log ρ < w.re) : t w ∈ logBox axes ρ := by
    intro j; by_cases hj : j = i
    · subst j; simpa [t,logDomain,hi] using h
    · unfold t; rw [Function.update_of_ne hj]; exact logBranch_mem hy j
  have ht' (w : ℂ) : AnalyticAt ℂ t w := by
    apply analyticAt_pi_iff.mpr
    intro j; by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact analyticAt_id
    · simp only [Function.update_of_ne hj]; exact analyticAt_const
  have he (w : ℂ) : t (w+Unipotent.turn) = step i (t w) := by
    funext j; by_cases hj : j = i
    · subst j; simp [t]
    · simp [t,Function.update_of_ne hj,step_other hj]
  have ht₀ : t (-Complex.log (y i)) = logBranch axes y := by
    unfold t
    rw [show -Complex.log (y i) = logBranch axes y i by simp [logBranch,hi],Function.update_eq_self]
  have htz : t (-Complex.log z) = logBranch axes (Function.update y i z) := by
    funext j; by_cases hj : j = i
    · subst j; simp [t,logBranch,hi]
    · simp [t,logBranch,hj]
  let v : block m.transition χ := ⟨u,hχ⟩
  obtain ⟨v',hslice⟩ := gauge_slice (fun j ↦ unip_nil m.commute χ j (char_ne m.character_unit χ j))
    (unip_commute m.commute χ) hi (logBranch axes y) v
  have hv : (RankDisk.twist m.commute m.character_unit χ i (-Complex.log z) v' : Cn k) ∈
      (m.q (t (-Complex.log z))).fil p := by
    have hu' := (m.mem_gauged p v.val).mp hu
    rw [fullGauge_block m.commute m.character_unit χ _ _ v,blockGauge_apply,
      Submodule.coe_smul_of_tower,← htz] at hu'
    unfold t at hu'
    rw [hslice] at hu'
    exact (Submodule.smul_mem_iff _ (scalar_ne _ _ _)).mp hu'
  have hh := hw (-Real.log ρ) (m.q ∘ t) (fun w h ↦ (m.horiz _ (ht w h)).comp (ht' w))
    (fun w h v ↦ by
      rw [Function.comp_apply,he]
      exact m.transition_isometry hi (ht w h) v)
    (-Complex.log (y i)) (by simpa only [Complex.neg_re,Complex.log_re] using hx)
    (-Complex.log z) (by simpa only [Complex.neg_re,Complex.log_re] using hz) v' hv
  simp only [Function.comp_apply,ht₀] at hh
  dsimp only
  have hcenter := hslice (-Complex.log (y i))
  change gauge axes _ (t _) v = _ at hcenter
  rw [ht₀] at hcenter
  rw [logPart_joint m.commute m.character_unit χ axes y v,hcenter]
  exact hh

/-- An actual centre readout for a slice of a crossing, with a uniform
polylogarithmic cost in all normal radii. -/
theorem cross_block_readout (hi : i ∈ axes) (p : ℤ) (χ : Character m.transition) :
    ∃ (δ R₀ C : ℝ) (l : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ᶠ y in 𝓝[sncBox axes ρ] (0 : Cn n),
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 → ∃ L : Cn k →ₗ[ℂ] (Fin (m.rankAtCenter p) → ℂ),
      ∀ z : ℂ, dist (-Complex.log z) (-Complex.log (y i)) ≤
        (-Real.log ‖y i‖ - -Real.log ρ)/2 * δ →
        ∀ u ∈ m.gauged p (Function.update y i z), u ∈ block m.transition χ →
        ∀ v, L u = L v → ‖u‖ ≤ 3 * (C * logs axes y ^ l)^2 * ‖v‖ := by
  obtain ⟨δ,R₀,hδ,_,hproj⟩ := m.cross_block_projection hi p χ
  obtain ⟨C,l,hC,hbound⟩ := hodge_logs m.horiz m.hs m.hsρ
    (moderate_logPart m.commute m.character_unit axes ρ)
  refine ⟨δ,R₀,C,l,hδ,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with y hy hb hx
  let A := m.q (logBranch axes y)
  let g := logPart m.commute m.character_unit axes y
  let e := (finBasisOfFinrankEq ℂ (A.fil p) (m.rank_eq hb p)).equivFun
  let P := (A.P p).toLinearMap.codRestrict (A.fil p) (A.P_mem p)
  refine ⟨e.toLinearMap.comp (P.comp g.toLinearMap),?_⟩
  intro z hz u hu hχ v he
  have hp : A.P p (g u) = A.P p (g v) := congrArg Subtype.val
    (e.injective (show e (P (g u)) = e (P (g v)) from he))
  let K := C * logs axes y ^ l
  have hk : 0 ≤ K := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _)
  have ha : hodgeNorm A (g u) ≤ 3 * hodgeNorm A (A.P p (g u)) := hproj y hb hx z hz u hu hχ
  rw [hp] at ha
  calc
    ‖u‖ ≤ K * hodgeNorm A (g u) := (hy u).2
    _ ≤ K * (3 * (K * ‖v‖)) := mul_le_mul_of_nonneg_left (ha.trans
      (mul_le_mul_of_nonneg_left ((contract A p _).trans (hy v).1) (by norm_num))) hk
    _ = 3 * K^2 * ‖v‖ := by ring

/-- No asymptotic or rank assumption. Even when there are other eigenvalues,
only the step being tested has to land in this primary space. -/
theorem cross_limit_of_block (p : ℤ) (χ : Character m.transition)
    (hχ : ∀ t ∈ sncBox axes ρ, m.gauged p t ≤ block m.transition χ) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n)) (m.gauged p)) = m.rankAtCenter p := by
  have hρ := m.hs.trans m.hsρ
  have ha : AnnularLifts axes (m.gauged p) := by
    refine RankCross.annular hρ (fun _ ht ↦ m.hasColumns_fullGauge p ht) ?_
    intro i hi
    obtain ⟨δ,R₀,C,l,hδ,hC,hw⟩ := m.cross_block_readout hi p χ
    refine ⟨δ,R₀,C,l,hδ,hC,?_⟩
    filter_upwards [hw] with y hy hr
    obtain ⟨L,hL⟩ := hy hr
    exact ⟨L,fun z hz hd u hu ↦ hL z hd u hu (hχ _ hz hu)⟩
  rw [snc_nhds_eq_regular _ hρ]
  refine finrank_limitSpan_of_minimum ?_ ?_ ha.minimum
  · rw [← snc_nhds_eq_regular _ hρ]
    filter_upwards [self_mem_nhdsWithin] with t ht using m.hasColumns_fullGauge p ht
  · rw [← snc_nhds_eq_regular _ hρ]
    filter_upwards [self_mem_nhdsWithin] with t ht using (m.gauged_rank p ht).le

/-- Arbitrarily many normal axes, one primary eigenvalue per axis. Neither
finite order nor a prescribed Jordan type nor a limiting flag is assumed. -/
theorem cross_limit_primary (p : ℤ)
    (hn : ∀ i ∈ axes, ∃ μ : ℂ, IsNilpotent (m.transition i - μ • 1)) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n)) (m.gauged p)) ≤ m.rankAtCenter p := by
  have hall (j : Fin n) : ∃ μ : ℂ, IsNilpotent (m.transition j - μ • 1) := by
    by_cases hj : j ∈ axes
    · exact hn j hj
    · refine ⟨1,?_⟩
      rw [transition,ite_eq_right hj,one_smul,sub_self]
      exact IsNilpotent.zero
  choose c hc using hall
  have ht : joint m.transition c = ⊤ := by
    apply top_unique
    intro u _
    simp only [joint,Submodule.mem_iInf]
    intro j; apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    obtain ⟨l,hl⟩ := hc j
    exact ⟨l,by rw [hl,LinearMap.zero_apply]⟩
  by_cases h₀ : joint m.transition c = ⊥
  · have hbot : (⊤ : Submodule ℂ (Cn k)) = ⊥ := ht.symm.trans h₀
    have h := Submodule.finrank_mono (show limitSpan (𝓝[sncBox axes ρ] (0 : Cn n))
      (m.gauged p) ≤ ⊤ from le_top)
    rw [hbot,finrank_bot] at h
    exact h.trans (Nat.zero_le _)
  · exact (m.cross_limit_of_block p ⟨c,h₀⟩ (fun _ _ ↦ le_top.trans ht.ge)).le

end BoxMarking

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
/-- Rank bound for a crossing of arbitrary codimension with primary monodromies. -/
theorem rankBound_cross_primary (p : ℤ)
    (hn : ∀ i ∈ normalAxes I.n I.C.dim, ∃ μ : ℂ, IsNilpotent (I.m.transition i - μ • 1)) :
    I.RankBound p :=
  I.m.cross_limit_primary p hn

omit [IsOpenImmersion j.hom] in
theorem rankBound_cross_unipotent (p : ℤ)
    (hn : ∀ i ∈ normalAxes I.n I.C.dim, IsNilpotent (I.m.transition i - 1)) :
    I.RankBound p :=
  I.rankBound_cross_primary p (fun i hi ↦ ⟨1,by simpa only [one_smul] using hn i hi⟩)

/-- Only the selected real meridians are tested, at the radius of the marking.
Triviality on omitted components follows from the actual transport. -/
theorem rankBound_cross_meridian (p : ℤ)
    (hm : ∀ l, (I.ι l).val ∈ D.boundary.selected →
      IsNilpotent ((r.axisReturn D I.ι I.C I.m.hs I.m.hsρ l).val.toLinearMap - 1 :
        Module.End ℝ (Commutant (J := J) G H F.A F.q F.i₀))) : I.RankBound p := by
  obtain ⟨hu,_⟩ := r.crossing_unipotent h a D I.ι I.C I.m hm
  exact I.rankBound_cross_unipotent p (fun i _ ↦ hu i)

/-- No monodromy hypothesis is needed if every normal component is omitted. -/
theorem rankBound_cross_omitted (p : ℤ)
    (ho : ∀ l, (I.ι l).val ∉ D.boundary.selected) : I.RankBound p :=
  I.rankBound_cross_meridian p (fun l hl ↦ ((ho l) hl).elim)
end GeneralChart
end SelectedFrame.Restriction

#print axioms Higgs.Plucker.RankCross.gauge_slice
#print axioms Higgs.Plucker.RankCross.annular
#print axioms SelectedFrame.Restriction.BoxMarking.cross_block_projection
#print axioms SelectedFrame.Restriction.BoxMarking.cross_block_readout
#print axioms SelectedFrame.Restriction.BoxMarking.cross_limit_of_block
#print axioms SelectedFrame.Restriction.BoxMarking.cross_limit_primary
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_cross_primary
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_cross_unipotent
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_cross_meridian
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_cross_omitted
end Positive.Active
