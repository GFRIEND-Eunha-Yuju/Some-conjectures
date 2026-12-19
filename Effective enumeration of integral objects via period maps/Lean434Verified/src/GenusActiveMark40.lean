import GenusBaseEstimate40
import DengOmittedPatch
import DengBoxTransport
import DengOmittedGauge
import DengActiveAxis
import GenusPullGauge40

/-! # Horizontal descent and estimates using only the active logarithms -/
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
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback

open SelectedFrame.Restriction.BoxMarking
namespace Higgs.Plucker.GeneralSNC
open Unipotent BaseGauge
local instance (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Algebra ℚ (Module.End ℂ W) := Algebra.compHom _ (algebraMap ℚ ℂ)
attribute [local instance] charsFintype
variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {T : Fin n → Module.End ℂ B} (hc : ∀ i j, Commute (T i) (T j))
  (hu : ∀ χ : Character T, ∀ i, ‖χ.val i‖ = 1) (A O : Finset (Fin n))

/-- Keep the original ordered gauge. Zero logarithms on invisible blocks
permit evaluating its polynomial estimate with the omitted arguments set to zero. -/
theorem moderate_active_logPart (ρ : ℝ) (hid : ∀ i ∈ O, T i = 1) :
    Moderate (A \ O) ρ (logPart hc hu A) := by
  choose C k hC hb using fun χ : Character T ↦ gaugeBound_logs (unip hc χ) A
  let N := Finset.univ.sup k
  let D := ∑ χ, C χ * ‖component hc χ‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun χ _ ↦ mul_nonneg (hC χ).le (norm_nonneg (component hc χ))
  refine ⟨D+1,N,by positivity,Eventually.of_forall fun y v ↦ ?_⟩
  let t : Cn n := fun i ↦ if i ∈ O then 0 else y i
  have eq : logPart hc hu A y = logPart hc hu A t := by
    apply LinearEquiv.ext
    intro x
    simp only [logPart,LinearEquiv.trans_apply]
    apply congrArg (assemble hc)
    funext χ
    let hnil := fun i ↦ unip_nil hc χ i (char_ne hu χ i)
    suffices ∀ L : List (Fin n), orderedGauge hnil (logBranch A y) L (component hc χ x) =
        orderedGauge hnil (logBranch A t) L (component hc χ x) from this A.toList
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [orderedGauge,LinearEquiv.trans_apply,ih]
      by_cases hi : i ∈ O
      · have hz := (invisible_character hc hu (hid i hi) χ).2
        change IsNilpotent.exp ((logBranch A y i / Unipotent.turn) • monodromyLog (unip hc χ i)) _ =
          IsNilpotent.exp ((logBranch A t i / Unipotent.turn) • monodromyLog (unip hc χ i)) _
        rw [hz,smul_zero,smul_zero]
      · simp [logBranch,t,hi]
  have el : logs (A \ O) y = logs A t := by
    unfold logs
    calc
      _ = ∏ i ∈ A \ O, (1 + |Real.log ‖t i‖|) := Finset.prod_congr rfl fun i hi ↦ by
        simp [t,(Finset.mem_sdiff.mp hi).2]
      _ = _ := Finset.prod_subset Finset.sdiff_subset fun i hi hn ↦ by
        have ho : i ∈ O := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hi,h⟩)
        simp [t,ho]
  rw [eq,el]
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

theorem active_rows (hid : ∀ i ∈ O, T i = 1) (ρ : ℝ) (x : B) (hx : x ≠ 0) :
    ∃ (L : B →ₗ[ℂ] ℂ) (α : Fin n → ℝ), (∀ t ∈ sncBox A ρ, ∀ v,
      L ((logPart hc hu A t).symm v) = twist (A \ O) α t * L ((fullGauge hc hu A (logBranch A t)).symm v)) ∧
      L x ≠ 0 := by
  have hχ : ∃ χ, component hc χ x ≠ 0 := by
    by_contra! hall
    exact hx (by simpa [hall] using (sum_components hc x).symm)
  obtain ⟨χ,hχ⟩ := hχ
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hχ)
  refine ⟨f.toLinearMap.comp (component hc χ).toLinearMap,fun i ↦ -weight (χ.val i),?_,?_⟩
  · intro t ht v
    change f (component hc χ _) = _ * f (component hc χ _)
    have e : twist (A \ O) (fun i ↦ -weight (χ.val i)) t = twist A (fun i ↦ -weight (χ.val i)) t := by
      apply Finset.prod_subset Finset.sdiff_subset
      intro i hi hn
      have ho : i ∈ O := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hi,h⟩)
      simp [(invisible_character hc hu (hid i ho) χ).1]
    rw [component_untwist,scalar_eq_twist A ht,map_smul,smul_eq_mul,e]
  · change f (component hc χ x) ≠ 0
    rw [hf]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hχ)

end Higgs.Plucker.GeneralSNC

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

open Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {A O : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ A ρ s)

/-- Only normalize the omitted logarithms. The retained coordinates may
lie on arbitrarily high sheets and are never moved by this argument. -/
private theorem partial_principal {X : Type} (g : Cn n → X) (sub : O ⊆ A)
    (h : ∀ i ∈ O, ∀ z ∈ logBox A ρ, g (step i z) = g z) {z : Cn n} (hz : z ∈ logBox A ρ) :
    g (logBranch O (logProjection O z)) = g z := by
  let p := logBranch O (logProjection O z)
  let b (S : Finset (Fin n)) : Cn n := fun j ↦ if j ∈ S then p j else z j
  have aux (S : Finset (Fin n)) (hs : S ⊆ O) : b S ∈ logBox A ρ ∧ g (b S) = g z := by
    induction S using Finset.induction_on with
    | empty => simpa [b] using hz
    | @insert i S hi ih =>
      obtain ⟨hm,he⟩ := ih ((Finset.subset_insert _ _).trans hs)
      have ho := hs (Finset.mem_insert_self i S)
      have ha := sub ho
      let f (w : ℂ) : Cn n := Function.update (b S) i w
      have hf (w : ℂ) (hw : -Real.log ρ < w.re) : f w ∈ logBox A ρ := by
        intro j
        by_cases e : j = i
        · subst j; simpa [f,logDomain,ha] using hw
        · simpa only [f,Function.update_of_ne e] using hm j
      have hh (w : ℂ) (hw : -Real.log ρ < w.re) : g (f (w + Unipotent.turn)) = g (f w) := by
        have eq : f (w + Unipotent.turn) = step i (f w) := by
          funext j
          by_cases e : j = i
          · subst j; simp [f]
          · simp [f,step_other e,Function.update_of_ne e]
        rw [eq]; exact h i ho _ (hf w hw)
      have hc : -Real.log ρ < (z i).re := by simpa [logDomain,ha] using hz i
      have h₁ : f (z i) = b S := by
        rw [show z i = b S i by simp [b,hi]]; exact Function.update_eq_self _ _
      have h₂ : b (insert i S) = f (-Complex.log (down (z i))) := by
        funext j
        by_cases e : j = i
        · subst j; simp [b,p,f,logBranch,logProjection,down,ho]
        · simp [b,f,e]
      rw [h₂,eq_principal (c := -Real.log ρ) (fun w ↦ g (f w)) hh hc,h₁]
      exact ⟨hf _ (by simpa [down,Complex.log_re,Complex.norm_exp] using hc),he⟩
  have e : b O = p := by
    funext i
    by_cases hi : i ∈ O <;> simp [b,p,logBranch,logProjection,hi]
  exact (congrArg g e.symm).trans (aux O (Finset.Subset.refl O)).2


private theorem partial_horizontal (sub : O ⊆ A) (hid : ∀ i ∈ O, m.transition i = 1)
    {z : Cn n} (hz : z ∈ logBox (A \ O) ρ) (hne : ∀ i ∈ O, z i ≠ 0) :
    HAt (m.q ∘ logBranch O) z := by
  have hm : logBranch O z ∈ logBox A ρ := by
    intro i
    by_cases hi : i ∈ O
    · have he : ‖z i‖ < ρ := by simpa [logDomain,hi] using hz i
      simpa [logDomain,logBranch,hi,sub hi,Complex.log_re] using
        Real.log_lt_log (norm_pos_iff.mpr (hne i hi)) he
    · simpa [logDomain,logBranch,hi] using hz i
  have ha : AnalyticAt ℂ (boxBranch O z) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    have hp := (ContinuousLinearMap.proj i : Cn n →L[ℂ] ℂ).analyticAt z
    by_cases hi : i ∈ O
    · simp only [boxBranch,ite_eq_left hi]
      exact (branch_analytic (hne i hi)).comp (f := fun w : Cn n ↦ w i) hp
    · simp only [boxBranch,ite_eq_right hi]; exact hp
  have hc : boxBranch O z z = logBranch O z := by
    funext i
    by_cases hi : i ∈ O
    · simp [boxBranch,logBranch,branch,hi,hne i hi]
    · simp [boxBranch,logBranch,hi]
  rw [← hc] at hm
  have hs (i : Fin n) (hi : i ∈ O) (y : Cn n) (hy : y ∈ logBox A ρ) : m.q (step i y) = m.q y := by
    obtain ⟨e,he,_,hf⟩ := m.step_transport (sub hi)
    apply OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag.ext
    ext p v
    have hv : e v = v := DFunLike.congr_fun (he.trans (hid i hi)) v
    simpa only [hv] using hf y hy p v
  apply (Horizontal.comp (f := fun y ↦ (m.q y).fil) (φ := boxBranch O z) (m.horiz _ hm) ha).congr
  have hn : ∀ᶠ w in 𝓝 z, ∀ i ∈ O, w i ≠ 0 := eventually_all.mpr fun i ↦
    eventually_imp_distrib_left.mpr fun hi ↦ (continuous_apply i).continuousAt.eventually_ne (hne i hi)
  filter_upwards [ha.continuousAt.eventually ((logBox_open A).eventually_mem hm),hn] with w hw hnw
  have he : logProjection O (boxBranch O z w) = w := by
    funext i
    by_cases hi : i ∈ O
    · simp only [boxBranch,logProjection,ite_eq_left hi]; exact down_branch (hne i hi) (hnw i hi)
    · simp [boxBranch,logProjection,hi]
  have hq := partial_principal m.q sub hs hw
  rw [he] at hq
  simp only [Function.comp_apply,hq]

/-- The actual marked flag descends and extends horizontally on the active
logarithmic box, including all intersections of the omitted hyperplanes. -/
theorem extend_active (sub : O ⊆ A) (hid : ∀ i ∈ O, m.transition i = 1) :
    ∃ Q : Cn n → Flag (r.markedModel h a m.u), (∀ z ∈ logBox (A \ O) ρ, HAt Q z) ∧
      ∀ t ∈ sncBox A ρ, Q (logBranch (A \ O) t) = m.q (logBranch A t) := by
  let l : Fin n → Cn n →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  have hl (i) (_ : i ∈ O) : l i ≠ 0 := by
    intro he
    exact one_ne_zero (congrArg (fun g : Cn n →L[ℂ] ℂ ↦ g (fun _ ↦ 1)) he : (1 : ℂ) = 0)
  obtain ⟨Q,he,hQ,_⟩ := Higgs.Plucker.extend_hyperplanes (F := m.q ∘ logBranch O) O hl
    (logBox_open (A \ O) (ρ := ρ)) (fun _ hz hn ↦ m.partial_horizontal sub hid hz hn)
  refine ⟨Q,hQ,fun t ht ↦ ?_⟩
  have ht' : t ∈ sncBox (A \ O) ρ := fun i ↦ ⟨(ht i).1,fun hi ↦ (ht i).2 (Finset.mem_sdiff.mp hi).1⟩
  have hn (i : Fin n) (hi : i ∈ O) : l i (logBranch (A \ O) t) ≠ 0 := by
    change logBranch _ t i ≠ 0
    simpa [logBranch,hi] using (ht i).2 (sub hi)
  rw [he _ (logBranch_mem ht') hn,Function.comp_apply]
  congr 1
  funext i
  by_cases hi : i ∈ O
  · simp [logBranch,hi,sub hi]
  · simp [logBranch,hi]

open Higgs.Plucker.VolumeBound
/-- Two-sided Hodge estimates for the actual logarithmically corrected flag,
with no logarithmic losses along the omitted axes. -/
theorem active_hodge_logs (sub : O ⊆ A) (hid : ∀ i ∈ O, m.transition i = 1) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ v,
      let l := hlen (m.q (logBranch A t)) (logPart m.commute m.character_unit A t v)
      l ≤ C * logs (A \ O) t ^ d * ‖v‖ ∧ ‖v‖ ≤ C * logs (A \ O) t ^ d * l := by
  obtain ⟨Q,hQ,he⟩ := m.extend_active sub hid
  obtain ⟨C,d,hC,hh⟩ := hodge_logs hQ m.hs m.hsρ
    (moderate_active_logPart m.commute m.character_unit A O ρ hid)
  have hs : sncBox A ρ ⊆ sncBox (A \ O) ρ := fun _ ht i ↦
    ⟨(ht i).1,fun hi ↦ (ht i).2 (Finset.mem_sdiff.mp hi).1⟩
  refine ⟨C,d,hC,?_⟩
  filter_upwards [hh.filter_mono (nhdsWithin_mono _ hs),self_mem_nhdsWithin] with t hb ht v
  simpa only [he t ht] using hb v
open Higgs.Plucker.Transverse BaseChart GriffithsPatch
open private scaled_pivot from DengLimitRank
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement
set_option maxHeartbeats 4000000
/-- An honest system of compatible coefficients on all Griffiths patches.
Both the real monomial and the polynomial in logarithms use only active axes. -/
theorem active_chart_bound (sub : O ⊆ A) (hid : ∀ i ∈ O, m.transition i = 1)
    (hφ : HolOn φ (sncBox A ρ)) :
    ∃ (c : 𝓘 → Cn n → ℂ) (α : Fin n → ℝ) (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∃ l : ℝ,
      (∀ I : 𝓘, φ t ∈ I.domain h → HolAt (c I) t ∧ c I t ≠ 0 ∧
        l = ‖c I t‖ * Real.sqrt (I.metric h (φ t))) ∧
      (∀ I K : 𝓘, ∀ (hi : φ t ∈ I.domain h) (hk : φ t ∈ K.domain h),
        c I t * I.factor K h hi hk rfl = c K t) ∧
      l ≤ C * (monomial (A \ O) (-α) t * logs (A \ O) t ^ k) ∧
      l⁻¹ ≤ C * (monomial (A \ O) α t * logs (A \ O) t ^ k) := by
  let u := logPart m.commute m.character_unit A
  let f := fun t ↦ fullGauge m.commute m.character_unit A (logBranch A t)
  let q := fun t ↦ m.q (logBranch A t)
  let P₀ (l : Cn k →ₗ[ℂ] ℂ) (α : Fin n → ℝ) : Prop := ∀ t ∈ sncBox A ρ, ∀ v,
    l ((u t).symm v) = twist (A \ O) α t * l ((f t).symm v)
  obtain ⟨rows,α,C,hC,he,hw⟩ := exists_uniform_separating_rows P₀ (by simp [P₀])
    (active_rows m.commute m.character_unit A O hid ρ) (U := m.correctedStep u) (r := m.rankAtCenter)
    (S := (r.markedModel h a m.u).steps) (l := 𝓝[sncBox A ρ] (0 : Cn n)) m.logarithmic_rank_arbitrary
  obtain ⟨D,k,hD,hd⟩ := m.active_hodge_logs sub hid
  let S := (r.markedModel h a m.u).steps
  let N := ∑ p ∈ S, m.rankAtCenter p
  let c := Real.sqrt (∏ p ∈ S, ((m.rankAtCenter p).factorial : ℝ))
  have hc : 0 < c := Real.sqrt_pos.mpr (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  let δ := ∑ p ∈ S, ∑ i : Fin (m.rankAtCenter p), α p i.val
  refine ⟨m.pivot f rows,δ,c * (C*D)^N,k*N,mul_pos hc (pow_pos (mul_pos hC hD) N),?_⟩
  filter_upwards [hw,hd,self_mem_nhdsWithin] with t ht hdt hx
  have hK := mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (one_le_logs (A \ O) t)) k)
  have hb := scalar_bounds rows (u t).symm (q t).mem_hood (r := m.rankAtCenter)
    (fun p _ ↦ m.rank_eq hx p) hC hK (by
      intro v
      simpa only [u,LinearEquiv.apply_symm_apply] using hdt ((u t).symm v))
    (fun p hp v hv ↦ ht p hp _ ⟨v,hv,rfl⟩)
  have hx' : t ∈ sncBox (A \ O) ρ := fun i ↦ ⟨(hx i).1,fun hi ↦ (hx i).2 (Finset.mem_sdiff.mp hi).1⟩
  have h' := scaled_pivot (q t) rows α hx' (u t).symm (f t).symm
    (fun p hp j ↦ he p hp j t hx) hb
  dsimp only at h'
  rw [show stepRank (q t) = m.rankAtCenter from funext (m.rank_eq hx)] at h'
  refine ⟨Transverse.length rows (q t) (q t) (f t).symm,
    fun I hi ↦ m.pivot_spec f rows I hφ m.analyticRead_fullGauge hx hi h'.1,
    fun I K hi hk ↦ m.pivot_change f rows I K hx hi hk,?_⟩
  rw [pow_mul,mul_left_comm (c * _) (monomial _ _ _),mul_left_comm (c * _) (monomial _ _ _),
    mul_assoc c,← mul_pow,mul_assoc C]
  exact h'.2

end BoxMarking

namespace GeneralChart
open GriffithsPatch BoxMarking Deng.MetricCocycle
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.inc SheetModel.integral SheetModel.smooth SheetModel.proj
variable {r h a} {W : WindowCompletion P.O} {Y : SchFT ℂ} {π : Y ⟶ P.O} {d : ℕ}
    {D : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) d}
    {x : D.Z.ratPt} (I : r.GeneralChart h a D x)
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement
local notation "E₁" => D.μ.hom ⁻¹' W.edge
local notation "β" => restrictMap D.μ W.edge
local notation "T₁" => HolCocycle.pullAlong (baseCocycle h W) (β) (HolCocycle.hol_restrict D.μ W.edge)
local notation "A₁" => normalAxes I.n I.C.dim
local notation "O₁" => I.omittedAxes.toFinset
local notation "K₁" => (A₁) \ (O₁)
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 850000

/-- On the sheet, in the pulled-back atlas itself. There is no separation or
monodromy hypothesis: omitted directions are detected by the sheet. -/
theorem active_sheet_bound :
    ∃ (c : 𝓘 → Off (E₁) → ℂ) (l : Off (E₁) → ℝ) (α : Fin (I.n + I.C.dim) → ℝ)
      (C : ℝ) (k : ℕ), 0 < C ∧ ∀ᶠ p in punct (E₁) x,
      (∀ J : 𝓘, p ∈ (T₁).domain J → HolAt (c J) p ∧ c J p ≠ 0 ∧
        l p = ‖c J p‖ * Real.sqrt (baseMetric h W J ((β) p))) ∧
      (∀ J K : 𝓘, p ∈ (T₁).domain J → p ∈ (T₁).domain K →
        c J p * (T₁).factor J K p = c K p) ∧
      l p ≤ C * (monomial (K₁) (-α) (I.t p.val) * logs (K₁) (I.t p.val) ^ k) ∧
      (l p)⁻¹ ≤ C * (monomial (K₁) α (I.t p.val) * logs (K₁) (I.t p.val) ^ k) := by
  have sub : (O₁) ⊆ (A₁) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Set.mem_toFinset.mp hi
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hid : ∀ i ∈ (O₁), I.m.transition i = 1 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Set.mem_toFinset.mp hi
    exact I.omitted_transition j hj
  obtain ⟨c,α,C,k,hC,hc⟩ := I.m.active_chart_bound sub hid (crossingPlot_hol D I.ι I.C)
  let z := fun p : Off (E₁) ↦ I.t p.val
  have hz := crossing_coord D I.ι I.C
  have ht : Tendsto z (punct (E₁) x) (𝓝 0) := by
    rw [← hz.1]
    exact (hz.2.1 I.C.mem_patch).continuousAt.tendsto.comp (punct_nhds _ _)
  have hp : ∀ᶠ p in punct (E₁) x, HolAt z p ∧ z p ∈ I.box ∧ W.inside ((β) p) = I.plot (z p) := by
    filter_upwards [punct_mem (E₁) (I.C.open_patch.mem_nhds I.C.mem_patch)] with p hq
    have e : D.w.pt (D.sheetInv p) = p.val := D.sheetInv_active p
    have hb := hz.2.2.2.2.1 (D.sheetInv p) (by rw [e]; exact hq)
    rw [e] at hb
    refine ⟨(hz.2.1 hq).comp regAt_subtype_val,hb.1,?_⟩
    rw [← D.sheetInv_base p,D.inside_baseOpen]; exact hb.2.symm
  have hlim : Tendsto z (punct (E₁) x) (𝓝[I.box] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hp.mono fun _ hq ↦ hq.2.1⟩
  let T := T₁
  let c' := fun (J : 𝓘) (p : Off (E₁)) ↦ c J (z p)
  let l' := fun p ↦ ‖c' (T.anchor p) p‖ * Real.sqrt (baseMetric h W (T.anchor p) ((β) p))
  refine ⟨c',l',α,C,k,hC,?_⟩
  filter_upwards [hlim.eventually hc,hp] with p hb hv
  obtain ⟨l,hi,hk,hl,hl'⟩ := hb
  have hs (J : 𝓘) (hj : p ∈ T.domain J) : I.plot (z p) ∈ J.domain h := by rw [← hv.2.2]; exact hj
  have he (J : 𝓘) (hj : p ∈ T.domain J) : l = ‖c' J p‖ * Real.sqrt (baseMetric h W J ((β) p)) := by
    unfold baseMetric
    rw [hv.2.2]; exact (hi J (hs J hj)).2.2
  have hL : l' p = l := (he (T.anchor p) (T.mem_anchor p)).symm
  refine ⟨?_,?_,by rw [hL]; exact hl,by rw [hL]; exact hl'⟩
  · intro J hm
    have hJ := hi J (hs J hm)
    exact ⟨hJ.1.comp hv.1,hJ.2.1,hL.trans (he J hm)⟩
  · intro J K hJ hK
    change c J (z p) * baseFactor h W J K ((β) p) = c K (z p)
    rw [baseFactor_eq h W J K hJ hK]
    have htr (y : P.O.ratPt) (e : W.inside ((β) p) = y) (h₁ : y ∈ J.domain h) (h₂ : y ∈ K.domain h) :
        J.factor K h hJ hK rfl = J.factor K h h₁ h₂ rfl := by subst y; rfl
    rw [htr _ hv.2.2 (hs J hJ) (hs K hK)]
    exact hk J K _ _
end GeneralChart
end SelectedFrame.Restriction
end Positive.Active
end
