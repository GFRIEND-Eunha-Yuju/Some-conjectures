import DengVBHigher
import DengChartColumns
import DengRankClumping

/-! # Boundary tests for the actual saturated incidence filtration

The tests below use punctured columns in the corrected gauge. They require
neither a frame over a crossing nor any value assigned on the divisor.
The relative test uses only lifts of the jump and a subpolar lower bound
modulo the next step. The alternative step tests control limiting ranks.
For the actual system, `DengRankClumping` now supplies the limit-rank
bounds. We deduce adapted, locally split frames for every interval of the
saturated flag and vector bundles of constant rank for all jumps. This is
independent of any of the optional tests above. Algebraization is separate:
we give criteria using point-ideal cohomology or the actual Higgs arrows.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
open scoped TensorProduct
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame Deng.BlockRead
open Higgs.Plucker Higgs.Plucker.Transverse Higgs.Plucker.GeneralSNC
  Higgs.Plucker.GeneralSNC.Descent PolyDisc

namespace VBStrata
section Limits
variable {T : Type*} {l : Filter T} {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℂ W] {r : ℕ} {u : T → Fin r → W} {v : Fin r → W}

/-- No fixed nontrivial linear combination dies at the crossing. The
sequences detecting different combinations need not be the same. -/
def Noncollapse (l : Filter T) (u : T → Fin r → W) : Prop :=
  ∀ c : Fin r → ℂ, Tendsto (fun t ↦ ∑ i, c i • u t i) l (𝓝 0) → ∀ i, c i = 0

theorem Noncollapse.independent (hn : Noncollapse l u) (ht : Tendsto u l (𝓝 v)) :
    LinearIndependent ℂ v := by
  refine Fintype.linearIndependent_iff.mpr fun c he ↦ hn c ?_
  rw [← he]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.smul (tendsto_pi_nhds.mp ht i)

/-- In particular a lower bound on one cofinal set suffices. -/
theorem noncollapse_of_frequently {C : ℝ}
    (h : ∃ᶠ t in l, ∀ c : Fin r → ℂ, ‖c‖ ≤ C * ‖∑ i, c i • u t i‖) : Noncollapse l u := by
  intro c hc i
  by_cases he : c = 0
  · rw [he]; rfl
  have ht : Tendsto (fun t ↦ C * ‖∑ i, c i • u t i‖) l (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using (tendsto_const_nhds (x := C)).mul hc.norm
  obtain ⟨t,hb,hl⟩ := (h.and_eventually (ht.eventually (gt_mem_nhds (norm_pos_iff.mpr he)))).exists
  exact False.elim (not_lt_of_ge (hb c) hl)

/-- No normalization of the moving basis is necessary. An extra cluster
vector would give `r+1` independent vectors in a space of dimension ≤ `r`. -/
theorem limitSpan_le [FiniteDimensional ℂ W] {U : T → Submodule ℂ W}
    (ht : Tendsto u l (𝓝 v)) (hi : LinearIndependent ℂ v)
    (hm : ∀ᶠ t in l, ∀ i, u t i ∈ U t) (hr : ∀ᶠ t in l, finrank ℂ (U t) ≤ r) :
    finrank ℂ (limitSpan l U) ≤ r := by
  have sub : limitSpan l U ≤ Submodule.span ℂ (Set.range v) := by
    apply Submodule.span_le.mpr
    intro w hw
    by_contra hne
    let cons : W × (Fin r → W) → Fin (r+1) → W := fun z ↦ Fin.cons z.1 z.2
    have hcont : Continuous cons := by
      apply continuous_pi
      intro j
      cases j using Fin.cases with
      | zero => exact continuous_fst
      | succ j => exact (continuous_apply j).comp continuous_snd
    have near := (hcont.tendsto (w,v)).eventually (hi.finCons hne).eventually
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp near
    obtain ⟨t,⟨z,hz,hzu⟩,hm',hr',hb⟩ :=
      ((hw A hA).and_eventually (hm.and (hr.and (ht.eventually hB)))).exists
    have hind : LinearIndependent ℂ (cons (z,u t)) := hAB ⟨hz,hb⟩
    have hs : Submodule.span ℂ (Set.range (cons (z,u t))) ≤ U t := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      cases j using Fin.cases with
      | zero => exact hzu
      | succ j => exact hm' j
    have hk := (Submodule.finrank_mono hs).trans hr'
    rw [finrank_span_eq_card hind,Fintype.card_fin] at hk
    exact Nat.not_succ_le_self r hk
  exact (Submodule.finrank_mono sub).trans (by rw [finrank_span_eq_card hi,Fintype.card_fin])

theorem noncollapse_of_independent [NeBot l] (hi : LinearIndependent ℂ v)
    (ht : Tendsto u l (𝓝 v)) : Noncollapse l u := by
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ ↦
    tendsto_const_nhds.smul (tendsto_pi_nhds.mp ht i)) hc
end Limits

section Patches
variable {Y : SchFT ℂ} {D : Set Y.X} {k r : ℕ} {x : Y.ratPt}

theorem of_punct {Q : Y.ratPt → Prop} (h : ∀ᶠ z in punct D x, Q z.val) :
    ∀ᶠ z in away D x, Q z := by
  filter_upwards [eventually_comap.mp h, self_mem_nhdsWithin] with z hz ho
  exact hz ⟨z,ho⟩ rfl

/-- The lattice test gives an actual holomorphic representative, with no
prescribed values on the divisor. -/
theorem weight_rep (A : Patch D k) (hx : x ∈ A.U) (v : Y.ratPt → Cn k)
    (hw : WeightNear A.metric x (fun p ↦ v p.val.val)) :
    ∃ w : Y.ratPt → Cn k, HolAt w x ∧ w =ᶠ[away D x] v := by
  have h := A.mem_range hx (fun z ↦ A.basis z (v z))
  simp only [LinearEquiv.symm_apply_apply] at h
  obtain ⟨u,hu⟩ := h.mpr hw
  rw [Patch.read_apply,germ_eq] at hu
  refine ⟨repVec u,hol_repVec u,?_⟩
  exact of_punct (Q := fun z ↦ repVec u z = v z) (hu.mono fun z hz ↦ (A.basis z.val).injective hz)

theorem weight_limit (A : Patch D k) (hx : x ∈ A.U) (v : Y.ratPt → Cn k)
    (hw : WeightNear A.metric x (fun p ↦ v p.val.val)) :
    ∃ w, Tendsto v (away D x) (𝓝 w) := by
  obtain ⟨w,hh,he⟩ := weight_rep A hx v hw
  exact ⟨w x,(hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he⟩

theorem weight_of_hol (A : Patch D k) (hx : x ∈ A.U) {v : Y.ratPt → Cn k} (hv : HolAt v x) :
    WeightNear A.metric x (fun p ↦ v p.val.val) := by
  have h := A.mem_range hx (fun z ↦ A.basis z (v z))
  simp only [LinearEquiv.symm_apply_apply] at h
  refine h.mp ⟨fun i ↦ holGerm x (fun z ↦ v z i),?_⟩
  rw [Patch.read_apply,germ_eq]
  exact ((punct_nhds D x).eventually (repVec_germ hv)).mono fun z hz ↦ congrArg (A.basis z.val) hz

/-- An entirely punctured test: weight zero, incidence, and noncollapse.
No chosen generators of the extended step and no estimates on inverse
matrices or on arbitrary moving linear combinations occur here. -/
def Columns (A : Patch D k) (x : Y.ratPt) (P : Y.ratPt → Submodule ℂ (Cn k)) (r : ℕ) : Prop :=
  ∃ u : Fin r → Y.ratPt → Cn k, (∀ i, WeightNear A.metric x (fun p ↦ u i p.val.val)) ∧
    (∀ᶠ z in punct D x, ∀ i, u i z.val ∈ P z.val) ∧
    Noncollapse (punct D x) (fun z i ↦ u i z.val)

/-- Transfer from the punctured sheet to the whole log box, not just to a
single meridian. This is where the upper rank estimate is obtained. -/
theorem Columns.bound {A : Patch D k} {P : Y.ratPt → Submodule ℂ (Cn k)}
    (hc : Columns A x P r) (hx : x ∈ A.U) {B : Type} {l : Filter B}
    {U : B → Submodule ℂ (Cn k)} (f : B → Y.ratPt) (hf : Tendsto f l (away D x))
    (he : ∀ᶠ t in l, P (f t) = U t) (hr : ∀ᶠ t in l, finrank ℂ (U t) ≤ r) :
    finrank ℂ (limitSpan l U) ≤ r := by
  obtain ⟨u,hw,hm,hn⟩ := hc
  choose v hv using fun i ↦ weight_limit A hx (u i) (hw i)
  have ht : Tendsto (fun z i ↦ u i z) (away D x) (𝓝 v) := tendsto_pi_nhds.mpr hv
  refine limitSpan_le (ht.comp hf) (hn.independent (ht.comp (punct_val D x))) ?_ hr
  have hm' : ∀ᶠ z in away D x, ∀ i, u i z ∈ P z := of_punct (Q := fun z ↦ ∀ i, u i z ∈ P z) hm
  filter_upwards [he,hf.eventually hm'] with t h₁ h₂ i
  rw [← h₁]; exact h₂ i
/-- One scalar test, with any fixed linear readout. A coordinate minor
is obtained by taking a projection for `g`. -/
def readout (g : Cn k →ₗ[ℂ] Cn r) (v : Fin r → Cn k) : ℂ :=
  (Matrix.of fun i j ↦ g (v j) i).det

theorem independent_of_readout {g : Cn k →ₗ[ℂ] Cn r} {v : Fin r → Cn k}
    (hn : readout g v ≠ 0) : LinearIndependent ℂ v := by
  let R := Matrix.of fun i j ↦ g (v j) i
  have hi : Function.Injective R.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
  apply Fintype.linearIndependent_iff.mpr
  intro c he
  have hc : c = 0 := by
    apply hi
    rw [Matrix.mulVec_zero]
    have hm : R.mulVec c = g (∑ i, c i • v i) := by
      ext j
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,
        dotProduct,R,Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hm,he,map_zero]
  intro i
  rw [hc]; rfl

theorem analytic_readout {n : ℕ} (g : Cn k →ₗ[ℂ] Cn r) {w : Fin r → Cn n → Cn k}
    (hw : ∀ i, AnalyticAt ℂ (w i) 0) :
    AnalyticAt ℂ (fun t ↦ readout g (fun i ↦ w i t)) 0 := by
  simp only [readout,Matrix.det_apply',Matrix.of_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact ((ContinuousLinearMap.proj _ : Cn r →L[ℂ] ℂ).analyticAt _).comp
    ((g.toContinuousLinearMap.analyticAt _).comp (hw _))

/-- A lower estimate along an arbitrarily sparse approach suffices. In
particular `0 < β < 1` allows a lower bound that itself goes to zero. -/
theorem not_bigO_of_power {V : Type} [NormedAddCommGroup V] {l : Filter V}
    (hl : l ≤ 𝓝 0) {f : V → ℂ} {C β : ℝ} (hc : 0 < C) (hb : β < 1)
    (hf : ∃ᶠ t in l, t ≠ 0 ∧ ‖t‖ ^ β ≤ C * ‖f t‖) :
    ¬ Asymptotics.IsBigO l f (fun t ↦ t) := by
  intro ho
  obtain ⟨B,hB⟩ := Asymptotics.isBigO_iff.mp ho
  have hβ := sub_pos.mpr hb
  have ht : Tendsto (fun t : V ↦ ‖t‖ ^ (1-β)) l (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1-β) (Or.inr hβ.le)).tendsto
    rw [Real.zero_rpow hβ.ne'] at h
    exact h.comp (by simpa using (tendsto_id.mono_left hl).norm)
  have hs : Tendsto (fun t : V ↦ C * B * ‖t‖ ^ (1-β)) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C * B)).mul ht
  obtain ⟨t,⟨ht',hf'⟩,hb',hs'⟩ := (hf.and_eventually
    (hB.and (hs.eventually (gt_mem_nhds zero_lt_one)))).exists
  have hn := norm_pos_iff.mpr ht'
  rw [Real.rpow_sub hn, Real.rpow_one, ← mul_div_assoc, div_lt_iff₀ (Real.rpow_pos_of_pos hn _),
    one_mul,mul_assoc] at hs'
  exact not_lt_of_ge (hf'.trans (mul_le_mul_of_nonneg_left hb' hc.le)) hs'

/-- A single projected determinant which is not `O(‖t‖)` forces
noncollapse. Only the determinant test may be restricted to a thin
approach: the zero-weight condition is on a full punctured neighbourhood. -/
theorem noncollapse_of_readout {n : ℕ} {l : Filter (Cn n)} (hl : l ≤ 𝓝 0)
    [NeBot (punct D x)] (A : Patch D k) (hx : x ∈ A.U)
    {φ : Cn n → Y.ratPt} (hφ : HolAt φ 0) (he : φ 0 = x) (ht : Tendsto φ l (away D x))
    (u : Fin r → Y.ratPt → Cn k) (hw : ∀ i, WeightNear A.metric x (fun p ↦ u i p.val.val))
    (g : Cn k →ₗ[ℂ] Cn r)
    (hg : ¬ Asymptotics.IsBigO l (fun t ↦ readout g (fun i ↦ u i (φ t))) (fun t ↦ t)) :
    Noncollapse (punct D x) (fun z i ↦ u i z.val) := by
  choose w hh heq using fun i ↦ weight_rep A hx (u i) (hw i)
  have heq' : ∀ᶠ z in away D x, ∀ i, w i z = u i z := eventually_all.mpr heq
  have hi : readout g (fun i ↦ w i x) ≠ 0 := by
    intro hz
    apply hg
    have ha (i) : AnalyticAt ℂ (w i ∘ φ) 0 := by
      have hh' : HolAt (w i) (φ 0) := he.symm ▸ hh i
      exact holAt_iff.mp (hh'.comp hφ)
    have ho := (analytic_readout g ha).differentiableAt.isBigO_sub.mono hl
    simp only [Function.comp_apply,he,hz,sub_zero] at ho
    apply ho.congr' _ EventuallyEq.rfl
    filter_upwards [ht.eventually heq'] with t ht'
    exact congrArg (readout g) (funext ht')
  apply noncollapse_of_independent (independent_of_readout hi)
  apply tendsto_pi_nhds.mpr
  intro i
  exact ((hh i).continuousAt.tendsto.comp (punct_nhds D x)).congr'
    ((punct_val D x).eventually (heq i))
end Patches

/-! ## A relative test: no limit flag or separate step frames

Only the jump many lifts need to be estimated. The upper columns used
below are local on the *complement*, where they already exist. They need
neither growth estimates nor a consistent choice on overlaps. -/
section Relative
variable {Y : SchFT ℂ} {D : Set Y.X} {k d n : ℕ} {x : Y.ratPt}

/-- A bound on all representatives of the same class, equivalently on
quotient coordinates with respect to the quotient norm. -/
def Separated (P : Submodule ℂ (Cn k)) (v : Fin d → Cn k) (B : ℝ) : Prop :=
  ∀ (c : Cn d) (w : Cn k), (∑ i, c i • v i) - w ∈ P → ‖c‖ ≤ B * ‖w‖

variable {P Q : Submodule ℂ (Cn k)} {v : Fin d → Cn k} {B : ℝ}

theorem Separated.zero (h : Separated P v B) {c : Cn d} (hc : (∑ i, c i • v i) ∈ P) :
    c = 0 := by
  have ho := h c 0 (by rwa [sub_zero])
  simpa only [norm_zero,mul_zero,norm_le_zero_iff] using ho

theorem Separated.unique (h : Separated P v B) {c b : Cn d} {w : Cn k}
    (hc : (∑ i, c i • v i) - w ∈ P) (hb : (∑ i, b i • v i) - w ∈ P) : c = b := by
  apply sub_eq_zero.mp
  apply h.zero
  simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  simpa only [sub_sub_sub_cancel_right] using P.sub_mem hc hb

theorem Separated.append (h : Separated P v B) {u : Fin n → Cn k}
    (hi : LinearIndependent ℂ u) (hu : ∀ i, u i ∈ P) :
    LinearIndependent ℂ (Sum.elim v u) := by
  have hv : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [h.zero (c := c) (by rw [hc]; exact P.zero_mem)]; rfl
  apply hv.sum_type hi
  apply Submodule.disjoint_def.mpr
  intro w hw hw'
  have hs : Submodule.span ℂ (Set.range u) ≤ P := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact hu i)
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [h.zero (hs hw')]; simp

open Classical in
/-- A choice used only off the divisor. Uniqueness and holomorphy are
proved below, not postulated as part of a choice of coefficients. -/
def solve (P : Submodule ℂ (Cn k)) (v : Fin d → Cn k) (w : Cn k) : Cn d :=
  if h : ∃ c : Cn d, (∑ i, c i • v i) - w ∈ P then h.choose else 0

theorem solve_of_expansion {u : Fin n → Cn k} (hu : ∀ i, u i ∈ P)
    (h : Separated P v B) {w : Cn k} {c : Fin d ⊕ Fin n → ℂ}
    (he : ∑ i, c i • Sum.elim v u i = w) : solve P v w = fun i ↦ c (.inl i) := by
  have hm : (∑ i, c (.inl i) • v i) - w ∈ P := by
    rw [← he,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,sub_add_cancel_left]
    exact P.neg_mem (P.sum_mem fun i _ ↦ P.smul_mem _ (hu i))
  have he' : ∃ a : Cn d, (∑ i, a i • v i) - w ∈ P := ⟨_,hm⟩
  rw [solve,dite_eq_left he']
  exact h.unique he'.choose_spec hm

/-- Holomorphic coefficients in an independent *rectangular* family on
a plotted space. Use a constant left inverse only at the given point. -/
theorem hol_expansion {ι : Type} [Fintype ι] {a : ι → Y.ratPt → Cn k} {w : Y.ratPt → Cn k}
    (ha : ∀ i, HolAt (a i) x) (hw : HolAt w x)
    (hi : LinearIndependent ℂ (fun i ↦ a i x))
    (hs : ∀ᶠ z in 𝓝 x, w z ∈ Submodule.span ℂ (Set.range (fun i ↦ a i z))) :
    ∃ c : ι → Y.ratPt → ℂ, (∀ i, HolAt (c i) x) ∧
      ∀ᶠ z in 𝓝 x, ∑ i, c i z • a i z = w z := by
  obtain ⟨g,hg⟩ := (Fintype.linearCombination ℂ (fun i ↦ a i x)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  have hl : LinearIndependent ℂ (fun i ↦ g (a i x)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    have h : g (∑ i, c i • a i x) = c := DFunLike.congr_fun hg c
    simp only [map_sum,map_smul,he] at h
    exact congrFun h.symm i
  have hg' (t : Cn k) : HolAt g t := holAt_of_analyticAt (g.toContinuousLinearMap.analyticAt _)
  have hv (i) : HolAt (fun z ↦ g (a i z)) x := (hg' _).comp (ha i)
  have hl' : ∀ᶠ z in 𝓝 x, LinearIndependent ℂ (fun i ↦ g (a i z)) :=
    (tendsto_pi_nhds.mpr fun i ↦ (hv i).continuousAt.tendsto).eventually hl.eventually
  have hp : ∀ᶠ z in 𝓝 x, Submodule.span ℂ (Set.range (fun i ↦ g (a i z))) = ⊤ := by
    filter_upwards [hl'] with z hz
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hz,finrank_pi]
  obtain ⟨c,he,hc⟩ := exists_hol_frame_coefficients_of_span
    (s := fun z ↦ g (w z)) (v := fun i z ↦ g (a i z)) hp
    (fun i j ↦ (regAt_pi.mp (hv i) j).eventually)
    (fun j ↦ (regAt_pi.mp ((hg' _).comp hw) j).eventually)
  refine ⟨c,fun i ↦ (hc i).self_of_nhds,?_⟩
  filter_upwards [hl',hs,he] with z hz hsp heq
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hsp
  have he' : (fun i ↦ c i z) = b := by
    apply hz.fintypeLinearCombination_injective
    rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,← heq,← hb,map_sum]
    simp only [map_smul]
  exact (congrArg (Fintype.linearCombination ℂ (fun i ↦ a i z)) he').trans hb

/-- The only upper-step regularity used here is on the puncture. -/
def UpperColumns (P : Y.ratPt → Submodule ℂ (Cn k)) (n : ℕ) (x : Y.ratPt) : Prop :=
  ∃ u : Fin n → Y.ratPt → Cn k, LinearIndependent ℂ (fun i ↦ u i x) ∧
    (∀ i, HolAt (u i) x) ∧ ∀ᶠ z in 𝓝 x, ∀ i, u i z ∈ P z

structure RelativeAt (P Q : Submodule ℂ (Cn k)) (v : Fin d → Cn k) (n : ℕ) (B : ℝ) : Prop where
  le : P ≤ Q
  mem : ∀ i, v i ∈ Q
  rank : finrank ℂ Q = d + n
  sep : Separated P v B

theorem RelativeAt.span (h : RelativeAt P Q v n B) {u : Fin n → Cn k}
    (hi : LinearIndependent ℂ u) (hu : ∀ i, u i ∈ P) :
    Submodule.span ℂ (Set.range (Sum.elim v u)) = Q := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact h.mem i
    | inr i => exact h.le (hu i)
  · rw [finrank_span_eq_card (h.sep.append hi hu),Fintype.card_sum,Fintype.card_fin,
      Fintype.card_fin,h.rank]

theorem RelativeAt.spec (h : RelativeAt P Q v n B) {u : Fin n → Cn k}
    (hi : LinearIndependent ℂ u) (hu : ∀ i, u i ∈ P) {w : Cn k} (hw : w ∈ Q) :
    (∑ i, solve P v w i • v i) - w ∈ P := by
  rw [← h.span hi hu] at hw
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [solve_of_expansion hu h.sep he,← he,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,sub_add_cancel_left]
  exact P.neg_mem (P.sum_mem fun i _ ↦ P.smul_mem _ (hu i))

end Relative

section Extension
variable {Y : SchFT ℂ} {D : Set Y.X} {k d n : ℕ} {x : Y.ratPt}
  {P Q : Y.ratPt → Submodule ℂ (Cn k)} {v : Fin d → Y.ratPt → Cn k}
  {B : Y.ratPt → ℝ} {w : Y.ratPt → Cn k}

theorem hol_solve (hu : UpperColumns P n x) (hv : ∀ i, HolAt (v i) x) (hw : HolAt w x)
    (hr : ∀ᶠ z in 𝓝 x, RelativeAt (P z) (Q z) (fun i ↦ v i z) n (B z) ∧ w z ∈ Q z) :
    ∀ i, HolAt (fun z ↦ solve (P z) (fun i ↦ v i z) (w z) i) x := by
  obtain ⟨u,hi,hh,hm⟩ := hu
  let a (j : Fin d ⊕ Fin n) (z : Y.ratPt) := Sum.elim (fun i ↦ v i z) (fun i ↦ u i z) j
  have ha (j) : HolAt (a j) x := by
    cases j with
    | inl i => exact hv i
    | inr i => exact hh i
  have he : ∀ᶠ z in 𝓝 x, LinearIndependent ℂ (fun i ↦ u i z) :=
    (tendsto_pi_nhds.mpr fun i ↦ (hh i).continuousAt.tendsto).eventually hi.eventually
  have hi' : LinearIndependent ℂ (fun i ↦ a i x) :=
    hr.self_of_nhds.1.sep.append hi hm.self_of_nhds
  have hs : ∀ᶠ z in 𝓝 x, w z ∈ Submodule.span ℂ (Set.range (fun i ↦ a i z)) := by
    filter_upwards [he,hr,hm] with z hz hf hu
    exact (hf.1.span hz hu).symm ▸ hf.2
  obtain ⟨c,hc,heq⟩ := hol_expansion ha hw hi' hs
  intro i
  apply (hc (.inl i)).congr
  filter_upwards [heq,hr,hm] with z hz hf hu
  exact congrFun (solve_of_expansion hu hf.1.sep (c := fun j ↦ c j z) hz).symm i

/-- An assertion true on a punctured neighbourhood holds locally at
all sufficiently close points off the closed divisor. -/
theorem punct_local (hd : IsClosed D) {R : Y.ratPt → Prop}
    (hr : ∀ᶠ z in punct D x, R z.val) : ∀ᶠ z in punct D x, ∀ᶠ y in 𝓝 z.val, R y := by
  have hn := eventually_nhdsWithin_iff.mp (of_punct (Q := R) hr)
  filter_upwards [(punct_nhds D x).eventually (eventually_eventually_nhds.mpr hn)] with z hz
  have ht : Tendsto (fun p : Y.ratPt ↦ p.val.support) (𝓝 z.val) (𝓝 z.val.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto z.val
  filter_upwards [hz,ht.eventually (hd.isOpen_compl.mem_nhds z.property)] with y hy hy' using hy hy'

/-- The inverse estimate is needed only in the quotient directions. An
arbitrary section of the lower step has bounded ambient coordinates at the
centre; hence every one of its quotient coefficients is subpolar. -/
theorem extend_coefficients (hs : SNC Y.π D) (a : Equation D x)
    {C ε : ℝ} (hC : 0 < C) (hε : ε < 1) (hv : ∀ i, HolAt (v i) x) (hw : HolAt w x)
    (hr : ∀ᶠ z in punct D x, RelativeAt (P z.val) (Q z.val) (fun i ↦ v i z.val) n
      (C * a.radius z.val ^ (-ε)) ∧ UpperColumns P n z.val)
    (hm : ∀ᶠ z in punct D x, w z.val ∈ Q z.val) :
    ∃ c : Fin d → HolOs x, ∀ᶠ z in punct D x,
      (∑ i, (c i).rep z.val • v i z.val) - w z.val ∈ P z.val := by
  let f (z : Y.ratPt) := solve (P z) (fun i ↦ v i z) (w z)
  have he : ∀ᶠ z in punct D x, (∑ i, f z.val i • v i z.val) - w z.val ∈ P z.val := by
    filter_upwards [hr,hm] with z hz hmz
    obtain ⟨_,hi,_,hu⟩ := hz.2
    exact hz.1.spec hi hu.self_of_nhds hmz
  have hh : ∀ᶠ z in punct D x, ∀ i, HolAt (fun y ↦ f y i) z.val := by
    have ht := punct_local hs.isClosed (R := fun z ↦ RelativeAt (P z) (Q z)
      (fun i ↦ v i z) n (C * a.radius z ^ (-ε)) ∧ w z ∈ Q z)
      ((hr.and hm).mono fun _ h ↦ ⟨h.1.1,h.2⟩)
    filter_upwards [ht,hr,(punct_nhds D x).eventually hw.eventually,
      (punct_nhds D x).eventually (eventually_all.mpr fun i ↦ (hv i).eventually)] with z hz h hrw hrv
    exact hol_solve (B := fun z ↦ C * a.radius z ^ (-ε)) h.2 hrv hrw hz
  have hb : ∀ᶠ z in punct D x, ‖f z.val‖ ≤ (C * (‖w x‖ + 1)) * a.radius z.val ^ (-ε) := by
    have hw' := hw.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖w x‖))
    filter_upwards [hr,he,(punct_nhds D x).eventually hw', (punct_val D x).eventually
      (a.pos hs.isClosed)] with z hz he' hwz ha
    apply (hz.1.sep _ _ he').trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwz.le hC.le)
      (Real.rpow_nonneg ha.le _)
  have ex (i : Fin d) : ∃ c : HolOs x, ∀ᶠ z in punct D x, c.rep z.val = f z.val i := by
    let F (p : OffOn D Set.univ) := f p.val.val i
    have hF : ∀ᶠ p in punctOn D x Set.univ, HolAt F p := by
      filter_upwards [(punctOn_val D x Set.univ).eventually hh] with p hp
      exact RegAt.comp (f := fun p : OffOn D Set.univ ↦ p.val.val) (hp i) (hol_val_val p)
    have hB (b : Equation D x) : ∃ η M : ℝ, η < 1 ∧ 0 < M ∧ ∀ᶠ p in punctOn D x Set.univ,
        ‖F p‖ ≤ M * b.radius p.val.val ^ (-η) := by
      have hc : 0 < C * (‖w x‖ + 1) := by positivity
      obtain ⟨M,hM,hb'⟩ := offOn_subpolar_change hs.isClosed a b
        (f := fun p : OffOn D Set.univ ↦ ‖F p‖) (ε := ε) hc (by
          filter_upwards [(punctOn_val D x Set.univ).eventually hb] with p hp
          exact (norm_le_pi_norm (f p.val.val) i).trans hp)
      exact ⟨ε,M,hε,hM,hb'⟩
    obtain ⟨c,hc,_⟩ := existsUnique_offOn_snc hs isOpen_univ (Set.mem_univ x) hF hB
    refine ⟨c,?_⟩
    filter_upwards [eventually_comap.mp hc] with z hz using hz ⟨z,Set.mem_univ _⟩ rfl
  choose c hc using ex
  refine ⟨c,?_⟩
  filter_upwards [he,eventually_all.mpr hc] with z hz heq
  simp only [heq]; exact hz

end Extension
section Quotient
open scoped Classical
variable {Y : SchFT ℂ} {D : Set Y.X} {k d n : ℕ} {x : Y.ratPt}
  (S : System D k) (i : Y.ratPt) {P Q : Y.ratPt → Submodule ℂ (Cn k)}
  {v : Fin d → Y.ratPt → Cn k}

/-- Actual incidence in the chosen chart. -/
def localStep (R : Y.ratPt → Submodule ℂ (Cn k)) (z : Y.ratPt) : Submodule ℂ (Cn k) :=
  (R z).comap ((S.chart i).basis z).toLinearMap

/-- Equality of projected sections is exactly a punctured congruence.
This does not identify the fibre of a quotient with a quotient of fibres. -/
theorem project_sum_iff (h : S.prolong P ≤ S.prolong Q) (hi : x ∈ (S.chart i).U)
    (hv : ∀ j, HolAt (v j) x) (s : Fin d → (S.prolong Q).mod x)
    (hs : ∀ j, (s j).val = S.liftVec i (v j) x) (c : Fin d → HolOs x)
    (w : (S.prolong Q).mod x) (u : Fin k → HolOs x) (hu : S.coords i x u = w.val) :
    (∑ j, c j • project h x (s j)) = project h x w ↔ ∀ᶠ z in punct D x,
      (∑ j, (c j).rep z.val • v j z.val) - repVec u z.val ∈ localStep S i P z.val := by
  let b : (S.prolong Q).mod x := ∑ j, c j • s j
  let t := (S.coords i x).symm b.val
  have ht : S.coords i x t = b.val := (S.coords i x).apply_symm_apply _
  have hb : (∑ j, c j • (show S.lattice x from S.liftVec i (v j) x)) = S.coords i x t := by
    rw [ht]
    let f : (S.prolong Q).mod x →ₗ[HolOs x] S.lattice x := (S.prolong Q x).subtype
    change _ = f (∑ j, c j • s j)
    rw [map_sum]
    simp only [map_smul,show ∀ j, f (s j) = S.liftVec i (v j) x from hs]
  have hg : germAt D x (fun z ↦ (S.chart i).basis z (repVec t z - repVec u z)) =
      (show S.lattice x from b.val - w.val).val := by
    rw [← ht,← hu,Submodule.coe_sub,S.coords_val i hi,S.coords_val i hi,
      Patch.read_apply,Patch.read_apply]
    simp only [map_sub]
    exact Germ.coe_sub (fun p : OffOn D Set.univ ↦ (S.chart i).basis p.val.val (repVec t p.val.val))
      (fun p ↦ (S.chart i).basis p.val.val (repVec u p.val.val))
  have hp : (∑ j, c j • project h x (s j)) = project h x b := by
    rw [show b = ∑ j, c j • s j from rfl,map_sum]; simp only [map_smul]
  rw [hp,project_eq_iff,S.mem_prolong P hg]
  have he := (S.liftVec_sum_iff i hi hv c t).mp hb
  exact eventually_congr (he.mono fun z hz ↦ by rw [hz]; rfl)

/-- Pointwise basis in the honest subquotient stalk. -/
theorem relative_basis (h : S.prolong P ≤ S.prolong Q) (hi : x ∈ (S.chart i).U)
    (hv : ∀ j, HolAt (v j) x) (s : Fin d → (S.prolong Q).mod x)
    (hs : ∀ j, (s j).val = S.liftVec i (v j) x)
    (a : Equation D x) {C ε : ℝ} (hC : 0 < C) (hε : ε < 1)
    (hr : ∀ᶠ z in punct D x, RelativeAt (localStep S i P z.val) (localStep S i Q z.val)
      (fun j ↦ v j z.val) n (C * a.radius z.val ^ (-ε)) ∧ UpperColumns (localStep S i P) n z.val) :
    ∃ b : Basis (Fin d) (HolOs x) (subquotient h x), ∀ j, b j = project h x (s j) := by
  have hli : LinearIndependent (HolOs x) (fun j ↦ project h x (s j)) := by
    refine Fintype.linearIndependent_iff.mpr fun c he j ↦ ?_
    have h0 : repVec (0 : Fin k → HolOs x) =ᶠ[𝓝 x] 0 := by
      have e := repVec_germ (k := k) (x := x) (v := fun _ ↦ 0) regAt_const
      have hz : (fun j : Fin k ↦ holGerm x (fun _ ↦ (0 : Cn k) j)) = 0 := by funext j; simp
      rw [hz] at e
      exact e
    have hm := (project_sum_iff S i h hi hv s hs c 0 0 (map_zero _)).mp
      (he.trans (map_zero _).symm)
    apply punctureHom_injective S.snc isOpen_univ (Set.mem_univ x)
    rw [map_zero,← Germ.coe_zero]
    apply Germ.coe_eq.mpr
    apply (punctOn_val D x Set.univ).eventually (p := fun z ↦ (c j).rep z.val = 0)
    filter_upwards [hr,hm,(punct_nhds D x).eventually h0] with z hz heq hz0
    rw [hz0,Pi.zero_apply,sub_zero] at heq
    exact congrFun (hz.1.sep.zero (c := fun b ↦ (c b).rep z.val) heq) j
  have hsp : ⊤ ≤ Submodule.span (HolOs x) (Set.range (fun j ↦ project h x (s j))) := by
    intro t _
    obtain ⟨w,rfl⟩ := (ModSh.Sub.inclusion h).range.mkQ_surjective x t
    let u := (S.coords i x).symm w.val
    have hu : S.coords i x u = w.val := (S.coords i x).apply_symm_apply _
    have hm : ∀ᶠ z in punct D x, repVec u z.val ∈ localStep S i Q z.val :=
      (S.coords_mem Q i hi u).mp (hu.symm ▸ w.property)
    obtain ⟨c,hc⟩ := extend_coefficients S.snc a hC hε hv (hol_repVec u) hr hm
    exact (Submodule.mem_span_range_iff_exists_fun (HolOs x)).mpr
      ⟨c,(project_sum_iff S i h hi hv s hs c w u hu).mpr hc⟩
  exact ⟨Basis.mk hli hsp,fun _ ↦ by simp⟩

/-- Subpolar control for a single local equation already yields a frame
on an open neighbourhood. Neither extended filtration step has been assumed
locally free; regularity of the projected sections is constructed here. -/
theorem relative_freeAt (h : S.prolong P ≤ S.prolong Q) (hi : x ∈ (S.chart i).U)
    (hv : ∀ j, HolAt (v j) x) (a : Equation D x) {C ε : ℝ} (hC : 0 < C) (hε : ε < 1)
    (hr : ∀ᶠ z in punct D x, RelativeAt (localStep S i P z.val) (localStep S i Q z.val)
      (fun j ↦ v j z.val) n (C * a.radius z.val ^ (-ε)) ∧ UpperColumns (localStep S i P) n z.val) :
    (subquotient h).FreeAt x (Fin d) := by
  have hn := punct_near (E := D) (Q := fun z ↦ RelativeAt (localStep S i P z) (localStep S i Q z)
    (fun j ↦ v j z) n (C * a.radius z ^ (-ε)) ∧ UpperColumns (localStep S i P) n z) hr
  have hnear := (((S.chart i).op.eventually_mem hi).and (eventually_all.mpr fun j ↦
    (hv j).eventually)).and hn
  let s (j : Fin d) : (S.prolong Q).mod.Raw := fun y ↦
    if h : S.liftVec i (v j) y ∈ S.prolong Q y then ⟨_,h⟩ else 0
  have hs : ∀ᶠ y in 𝓝 x, ∀ j, (s j y).val = S.liftVec i (v j) y := by
    filter_upwards [hnear] with y hy j
    have hm : S.liftVec i (v j) y ∈ S.prolong Q y := by
      apply (S.mem_prolong Q (S.liftVec_val i hy.1.1 (hy.1.2 j)).symm).mpr
      filter_upwards [hy.2] with z hz using hz.1.mem j
    simp only [s,dite_eq_left hm]
  refine ModSh.freeAt_iff_basis.mpr ⟨fun j y ↦ project h y (s j y),fun j ↦ ?_,?_⟩
  · apply (project h).regAt (s := s j)
    change S.bundle.RegAt x (fun y ↦ (s j y).val)
    exact (S.liftVec_reg i hi (hv j)).congr (hs.mono fun _ hy ↦ (hy j).symm)
  have ha := a.logLocus_mem (φ := fun _ ↦ (0 : Cn k)) regAt_const
  filter_upwards [hnear,hs,ha] with y hy he hb
  obtain ⟨b,hb⟩ := hb.2
  have heq : b.radius = a.radius := by funext z; simp only [Equation.radius,hb]
  apply relative_basis S i (n := n) h hy.1.1 hy.1.2 (fun j ↦ s j y) he b hC hε
  rw [heq]; exact hy.2

end Quotient
end VBStrata

attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
open LocalFrames VBStrata Higgs.Plucker.Unipotent
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "Δ₁" => (Set.range X.T.B.w.hom)ᶜ
local notation "k₀" => Module.finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)

/-- The columns are measured in the same patch as the full gauge, with
no assumptions about the representatives on the boundary. -/
def StepColumns (x : (Z₁).ratPt) (p : ℤ) : Prop :=
  Columns (𝒞 x).patch x (fun z ↦ (𝒞 x).m.gauged p ((𝒞 x).t z)) ((𝒞 x).m.rankAtCenter p)

/-- The *whole* box tends to the punctured neighbourhood, including
approaches with arbitrarily disparate speeds in different variables. -/
theorem chart_point_away (x : (Z₁).ratPt) :
    Tendsto (𝒞 x).point (𝓝[(𝒞 x).box] 0) (away Δ₁ x) := by
  let A := 𝒞 x
  have hc := crossing_coord X.T.B A.ι A.C
  have hz : A.t x = 0 := hc.1
  have he : A.point 0 = x := by rw [← hz]; exact crossing_inv X.T.B A.ι A.C A.C.mem_patch
  have hh : HolAt A.point 0 := hc.2.2.1 (fun i ↦ by simp [A.C.pos])
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht := hh.continuousAt.tendsto
    rw [he] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using (A.point_box ht).2.1

theorem bound_of_stepColumns (x : (Z₁).ratPt) (p : ℤ) (hc : X.StepColumns h x p) :
    (𝒞 x).RankBound p := by
  let A := 𝒞 x
  refine Columns.bound (U := A.m.gauged p) hc A.C.mem_patch A.point (X.chart_point_away h x) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using
      congrArg (A.m.gauged p) (A.point_box ht).2.2.1
  · filter_upwards [self_mem_nhdsWithin] with t ht using (A.m.gauged_rank p ht).le

/-- Conversely the normalized columns furnished by the project give a
weight-zero family. This identifies precisely the strength of the test. -/
theorem stepColumns_iff (x : (Z₁).ratPt) (p : ℤ) :
    X.StepColumns h x p ↔ (𝒞 x).RankBound p := by
  refine ⟨X.bound_of_stepColumns h x p,fun hb ↦ ?_⟩
  obtain ⟨_,v,hv,hi,_,hn⟩ := (𝒞 x).normal_columns p hb
  refine ⟨v,fun i ↦ weight_of_hol (𝒞 x).patch (𝒞 x).C.mem_patch (hv i),?_,?_⟩
  · filter_upwards [hn] with z hz i
    rw [← hz.2]; exact Submodule.subset_span ⟨i,rfl⟩
  · have hs := (X.r.generalSystem h X.T.B).snc
    have := punctOn_neBot hs.isClosed hs.isCartier isOpen_univ (Set.mem_univ x)
    have := (punctOn_val Δ₁ x Set.univ).neBot
    exact noncollapse_of_independent hi (tendsto_pi_nhds.mpr fun i ↦
      (hv i).continuousAt.tendsto.comp (punct_nhds Δ₁ x))

/-- Tests are local to a single rank and can be mixed across strata. The
meridian branch uses the real return only on *selected* components. -/
def StepTest (x : (Z₁).ratPt) (p : ℤ) : Prop :=
  X.StepColumns h x p ∨ (𝒞 x).m.SplitStep p ∨
  (∃ d : ℕ, 0 < d ∧ ∀ χ ψ : Character (𝒞 x).m.transition,
    ∀ i ∈ normalAxes (𝒞 x).n (𝒞 x).C.dim, χ.val i ^ d = ψ.val i ^ d) ∨
  ∀ a, ((𝒞 x).ι a).val ∈ X.T.B.boundary.selected →
    IsNilpotent ((X.r.axisReturn X.T.B (𝒞 x).ι (𝒞 x).C (𝒞 x).m.hs (𝒞 x).m.hsρ a).val.toLinearMap - 1 :
      Module.End ℝ (Commutant (J := J) G H F.A F.q F.i₀))

/-- A concrete way to discharge the first test. Incidence and weight
are neighbourhood assumptions; the one scalar estimate may be checked
on just one sequence approaching the origin of the corrected box. -/
theorem stepTest_of_minor (x : (Z₁).ratPt) (p : ℤ)
    (u : Fin ((𝒞 x).m.rankAtCenter p) → (Z₁).ratPt → Cn k₀)
    (hw : ∀ i, WeightNear (𝒞 x).patch.metric x (fun z ↦ u i z.val.val))
    (hm : ∀ᶠ z in punct Δ₁ x, ∀ i, u i z.val ∈ (𝒞 x).m.gauged p ((𝒞 x).t z.val))
    (g : Cn k₀ →ₗ[ℂ] Cn ((𝒞 x).m.rankAtCenter p)) {C β : ℝ} (hc : 0 < C) (hb : β < 1)
    (hg : ∃ᶠ t in 𝓝[(𝒞 x).box] 0, t ≠ 0 ∧ ‖t‖ ^ β ≤
      C * ‖readout g (fun i ↦ u i ((𝒞 x).point t))‖) : X.StepTest h x p := by
  let A := 𝒞 x
  have hs := (X.r.generalSystem h X.T.B).snc
  have := punctOn_neBot hs.isClosed hs.isCartier isOpen_univ (Set.mem_univ x)
  have := (punctOn_val Δ₁ x Set.univ).neBot
  have he : A.point 0 = x := by
    rw [← show A.t x = 0 from (crossing_coord X.T.B A.ι A.C).1]
    exact crossing_inv X.T.B A.ι A.C A.C.mem_patch
  have hh : HolAt A.point 0 := (crossing_coord X.T.B A.ι A.C).2.2.1 (fun i ↦ by simp [A.C.pos])
  exact .inl ⟨u,hw,hm,noncollapse_of_readout nhdsWithin_le_nhds A.patch A.C.mem_patch hh he
    (X.chart_point_away h x) u hw g (not_bigO_of_power nhdsWithin_le_nhds hc hb hg)⟩

theorem bound_of_stepTest (x : (Z₁).ratPt) (p : ℤ) (hc : X.StepTest h x p) :
    (𝒞 x).RankBound p := by
  rcases hc with hc|hs|⟨_,hd,hp⟩|hm
  · exact X.bound_of_stepColumns h x p hc
  · exact (𝒞 x).rankBound_mixed_split p hs
  · exact (𝒞 x).rankBound_mixed_powers p hd hp
  · exact (𝒞 x).rankBound_cross_meridian p hm

/-- No test is made on the open locus, or on zero and full ranks. -/
def TestAt (x : (Z₁).ratPt) (p : ℤ) : Prop :=
  x.val.support ∈ Δ₁ → 0 < (𝒞 x).m.rankAtCenter p →
    (𝒞 x).m.rankAtCenter p < k₀ → X.StepTest h x p

theorem bound_of_testAt (x : (Z₁).ratPt) (p : ℤ) (hc : X.TestAt h x p) :
    (𝒞 x).RankBound p := by
  by_cases hx : x.val.support ∈ Δ₁
  · exact (𝒞 x).rankBound_of_proper p fun hp hq ↦ X.bound_of_stepTest h x p (hc hx hp hq)
  · exact (𝒞 x).rankBound_off p hx

local notation "𝒫₁" => X.r.generalFlag h X.T.B

/-- The plateau case uses equality on the puncture alone. In particular
no regularity of either extended step is needed in that case. -/
theorem pair_freeAt (x : (Z₁).ratPt) (p q : ℤ) (eq : q = p+1)
    (a : (𝒫₁) q ≤ (𝒫₁) p)
    (hc : (𝒞 x).m.rankAtCenter q < (𝒞 x).m.rankAtCenter p → X.TestAt h x p ∧ X.TestAt h x q) :
    (subquotient a).FreeAt x (Fin ((𝒞 x).m.rankAtCenter p - (𝒞 x).m.rankAtCenter q)) := by
  subst q
  by_cases hj : (𝒞 x).m.rankAtCenter (p+1) < (𝒞 x).m.rankAtCenter p
  · obtain ⟨hl,hu⟩ := hc hj
    obtain ⟨A,hx,_⟩ := X.r.generalGrade_frame h X.T.B p x
      (X.bound_of_testAt h x _ hu) (X.bound_of_testAt h x _ hl)
    exact A.freeAt hx
  · have he := le_antisymm (le_of_not_gt hj) ((𝒞 x).rankAtCenter_anti (by omega : p ≤ p+1))
    rw [Nat.sub_eq_zero_of_le he.le]
    exact X.r.generalGrade_freeAt_plateau h X.T.B p x he

variable (j : ℤ)

local notation "𝒮" => X.r.generalSystem h X.T.B
local notation "𝓕" => X.r.generalFibreStep h X.T.B

/-- The reference chart reads the actual prolonged incidence condition
on its punctured neighbourhood, independently of any rank bound. -/
theorem localStep_gauged (x : (Z₁).ratPt) (p : ℤ) :
    ∀ᶠ z in punct Δ₁ x, localStep (𝒮) x ((𝓕) p) z.val = (𝒞 x).m.gauged p ((𝒞 x).t z.val) := by
  filter_upwards [punct_mem _ ((𝒞 x).C.open_patch.mem_nhds (𝒞 x).C.mem_patch)] with z hz
  apply Submodule.ext
  intro w
  exact X.r.generalFibreStep_iff h X.T.B x (z := z.val) hz z.property p w

/-- Local columns of the upper step are automatic *off* the divisor. In
particular no limiting statement for the upper step is needed. -/
theorem upperColumns_gauged (x : (Z₁).ratPt) (q : ℤ) :
    ∀ᶠ z in punct Δ₁ x, UpperColumns (localStep (𝒮) x ((𝓕) q)) ((𝒞 x).m.rankAtCenter q) z.val := by
  let A := 𝒞 x
  have he := punct_local (𝒮).snc.isClosed
    (R := fun y ↦ localStep (𝒮) x ((𝓕) q) y = A.m.gauged q (A.t y)) (X.localStep_gauged h x q)
  filter_upwards [punct_mem _ (A.C.open_patch.mem_nhds A.C.mem_patch),he] with z hz heq
  have ht : HolAt A.t z.val := (crossing_coord X.T.B A.ι A.C).2.1 hz
  have hc : HasColumns (A.m.gauged q) (A.m.rankAtCenter q) (A.t z.val) :=
    A.m.hasColumns_fullGauge q (A.at_off hz z.property).1
  obtain ⟨u,hi,hu⟩ := hc
  refine ⟨fun i y ↦ u i (A.t y),hi,fun i ↦ (holAt_of_analyticAt (hu i).1).comp ht,?_⟩
  filter_upwards [heq,ht.continuousAt.tendsto.eventually
    (eventually_all.mpr fun i ↦ (hu i).2)] with y hy hu' i
  rw [hy]; exact hu' i

/-- A direct test for a single quotient. Only the `rank p - rank q` lifts
are supplied, with weight zero and a subpolar bound modulo the upper step.
The exponent is for one local equation, not for all choices of equation. -/
def RelativeTest (x : (Z₁).ratPt) (p q : ℤ) : Prop :=
  let A := 𝒞 x
  let d := A.m.rankAtCenter p - A.m.rankAtCenter q
  ∃ (u : Fin d → (Z₁).ratPt → Cn k₀) (a : Equation Δ₁ x) (C ε : ℝ), 0 < C ∧ ε < 1 ∧
    (∀ i, WeightNear A.patch.metric x (fun z ↦ u i z.val.val)) ∧
    ∀ᶠ z in punct Δ₁ x, (∀ i, u i z.val ∈ A.m.gauged p (A.t z.val)) ∧
      Separated (A.m.gauged q (A.t z.val)) (fun i ↦ u i z.val) (C * a.radius z.val ^ (-ε))

theorem relative_pair_freeAt (x : (Z₁).ratPt) (p q : ℤ) (hpq : p ≤ q)
    (inc : (𝒫₁) q ≤ (𝒫₁) p) (hc : X.RelativeTest h x p q) :
    (subquotient inc).FreeAt x (Fin ((𝒞 x).m.rankAtCenter p - (𝒞 x).m.rankAtCenter q)) := by
  let A := 𝒞 x
  obtain ⟨u,a,C,ε,hC,hε,hw,hs⟩ := hc
  choose v hv he using fun i ↦ weight_rep A.patch A.C.mem_patch (u i) (hw i)
  have he' : ∀ᶠ z in away Δ₁ x, ∀ i, v i z = u i z := eventually_all.mpr he
  refine VBStrata.relative_freeAt (𝒮) x (P := (𝓕) q) (Q := (𝓕) p) (n := A.m.rankAtCenter q)
    inc A.C.mem_patch hv a hC hε ?_
  filter_upwards [punct_mem _ (A.C.open_patch.mem_nhds A.C.mem_patch),hs,
    (punct_val Δ₁ x).eventually he',X.localStep_gauged h x p,X.localStep_gauged h x q,
    X.upperColumns_gauged h x q] with z hz hs' heq hp hq hu
  refine ⟨?_,hu⟩
  rw [hp,hq]
  simp only [heq]
  exact ⟨A.m.gauged_anti (A.t z.val) hpq,hs'.1,(A.m.gauged_rank p (A.at_off hz z.property).1).trans
    (Nat.sub_add_cancel (A.rankAtCenter_anti hpq)).symm,hs'.2⟩

/-- At each positive boundary jump one may use the direct relative estimate
or the two step tests. An interior point or a plateau costs no hypotheses. -/
def RelativeJumpTest (i : Fin (l+1)) : Prop :=
  let p := j + (i.castSucc.val : ℤ)
  let q := j + (i.succ.val : ℤ)
  ∀ x : (Z₁).ratPt, x.val.support ∈ Δ₁ → 0 < X.weightJump h j i x →
    X.RelativeTest h x p q ∨ (X.TestAt h x p ∧ X.TestAt h x q)

theorem relative_jump_freeAt (i : Fin (l+1)) (hc : X.RelativeJumpTest h j i) (x : (Z₁).ratPt) :
    (subquotient (X.weight_le h j i)).FreeAt x (Fin (X.weightJump h j i x)) := by
  let p := j + (i.castSucc.val : ℤ)
  let q := j + (i.succ.val : ℤ)
  have eq : q = p+1 := by simp only [p,q,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,add_assoc]
  by_cases hx : x.val.support ∈ Δ₁
  · by_cases hj : 0 < X.weightJump h j i x
    · rcases hc x hx hj with hr|hs
      · exact X.relative_pair_freeAt h x p q (by omega) (X.weight_le h j i) hr
      · exact X.pair_freeAt h x p q eq (X.weight_le h j i) fun _ ↦ hs
    · exact X.pair_freeAt h x p q eq (X.weight_le h j i) fun hlt ↦ (hj (Nat.sub_pos_of_lt hlt)).elim
  · exact X.pair_freeAt h x p q eq (X.weight_le h j i) fun _ ↦
      ⟨fun h' ↦ (hx h').elim,fun h' ↦ (hx h').elim⟩

theorem relative_jump_vb (i : Fin (l+1)) (hc : X.RelativeJumpTest h j i) :
    (subquotient (X.weight_le h j i)).VB := fun x ↦ (X.relative_jump_freeAt h j i hc x).vbAt

/-- A test for one actual quotient, without any other part of the window,
a chosen top line, or any global generation condition. -/
def JumpTest (i : Fin (l+1)) : Prop := ∀ x, 0 < X.weightJump h j i x →
  X.TestAt h x (j + (i.castSucc.val : ℤ)) ∧ X.TestAt h x (j + (i.succ.val : ℤ))

theorem jump_freeAt (i : Fin (l+1)) (hc : X.JumpTest h j i) (x : (Z₁).ratPt) :
    (subquotient (X.weight_le h j i)).FreeAt x (Fin (X.weightJump h j i x)) := by
  refine X.pair_freeAt h x (j + (i.castSucc.val : ℤ)) (j + (i.succ.val : ℤ)) ?_
    (X.weight_le h j i) fun hj ↦ hc x (Nat.sub_pos_of_lt hj)
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,add_assoc]

theorem jump_vb (i : Fin (l+1)) (hc : X.JumpTest h j i) :
    (subquotient (X.weight_le h j i)).VB := fun x ↦ (X.jump_freeAt h j i hc x).vbAt

/-- For the entire window only the *first* occurrence of each interior
rank needs to be tested, and only on the boundary. -/
def Strata : Prop := ∀ (i : Fin (l+2)) (x : (Z₁).ratPt),
    (∀ k : Fin (l+2), k < i → (𝒞 x).m.rankAtCenter (j + (i.val : ℤ)) < (𝒞 x).m.rankAtCenter (j + (k.val : ℤ))) →
      X.TestAt h x (j + (i.val : ℤ))

theorem weightBounds_of_strata (hc : X.Strata h j) : X.WeightBounds h j := by
  apply X.weightBounds_of_drops h j
  intro i x hx hk hp hn
  exact X.bound_of_stepTest h x _ (hc i x hk hx hp hn)

theorem strata_vb (hc : X.Strata h j) (i : Fin (l+1)) :
    (subquotient (X.weight_le h j i)).VB :=
  fun x ↦ (X.weight_minor_free h j (X.weightBounds_of_strata h j hc) i x).2.vbAt

/-! ## The actual extension: no additional boundary hypotheses -/

/-- A simultaneous adapted frame in the lower step for *any* interval.
The same regular lifts of the quotient basis read out a basis in every
chart residue quotient on this open, even across different strata. -/
theorem interval_frame {p q : ℤ} (hpq : p ≤ q) (x : (Z₁).ratPt) :
    ∃ A : GradedFrame.Frame (ModSh.Sub.inclusion (X.r.generalFlag_antitone h X.T.B hpq))
        ((𝒞 x).m.rankAtCenter q) ((𝒞 x).m.rankAtCenter p - (𝒞 x).m.rankAtCenter q),
      x ∈ A.U ∧ ∀ y ∈ A.U, Reads (𝒮) x (P := (𝓕) q) (Q := (𝓕) p)
        (X.r.generalFlag_antitone h X.T.B hpq) A y := by
  exact (X.r.generalFlag_normal h X.T.B q x ((𝒞 x).rankBound_arbitrary q)).elim fun R hR ↦
    hR.elim fun v hv ↦
    (X.r.generalFlag_normal h X.T.B p x ((𝒞 x).rankBound_arbitrary p)).elim fun T hT ↦
    hT.elim fun w hw ↦
    (GradedFrame.exists_of_normals (𝒮) x (P := (𝓕) q) (Q := (𝓕) p)
      (L := R) (v := v) (R := T) (w := w) (X.r.generalFlag_antitone h X.T.B hpq)
      ((𝒮).center x) hv.1 hv.2.2.2 hw.1 hw.2.2.2).elim fun A ha ↦
      ⟨A,ha.1,fun y hy ↦ (ha.2 y hy).2⟩

/-- The right inverse is regular on the same open as the frame, not just a
choice of splittings of individual stalks. -/
theorem interval_split {p q : ℤ} (hpq : p ≤ q) (x : (Z₁).ratPt) :
    let a := X.r.generalFlag_antitone h X.T.B hpq
    ∃ U ∈ 𝓝 x, IsOpen U ∧ (subquotient a).FreeOn U
      (Fin ((𝒞 x).m.rankAtCenter p - (𝒞 x).m.rankAtCenter q)) ∧
      ∃ s, (subquotient a).HomRegOn ((𝒫₁) p).mod U s ∧
        ∀ y ∈ U, Function.RightInverse (s y) ((ModSh.Sub.inclusion a).range.mkQ y) := by
  obtain ⟨A,hx,_⟩ := X.interval_frame h hpq x
  exact ⟨A.U,A.op.mem_nhds hx,A.op,A.freeOn,A.splitting.map,A.splitting_reg,
    fun _ hy ↦ A.right_inverse hy⟩

theorem interval_minor_free {p q : ℤ} (hpq : p ≤ q) (x : (Z₁).ratPt) :
    let a := X.r.generalFlag_antitone h X.T.B hpq
    FibreMinor (ModSh.Sub.inclusion a) x ∧
      (subquotient a).FreeAt x (Fin ((𝒞 x).m.rankAtCenter p - (𝒞 x).m.rankAtCenter q)) := by
  obtain ⟨A,hx,_⟩ := X.interval_frame h hpq x
  exact ⟨FibreMinor.of_frame A hx,A.freeAt hx⟩

theorem interval_vb {p q : ℤ} (hpq : p ≤ q) :
    (subquotient (X.r.generalFlag_antitone h X.T.B hpq)).VB :=
  fun x ↦ (X.interval_minor_free h hpq x).2.vbAt

/-- Discharge the boundary argument of the existing window constructions. -/
theorem weightBounds_arbitrary : X.WeightBounds h j :=
  fun i x _ _ _ ↦ (𝒞 x).rankBound_arbitrary (j + (i.val : ℤ))

theorem weightJump_minor_free (i : Fin (l+1)) (x : (Z₁).ratPt) :
    FibreMinor (ModSh.Sub.inclusion (X.weight_le h j i)) x ∧
      (subquotient (X.weight_le h j i)).FreeAt x (Fin (X.weightJump h j i x)) :=
  X.weight_minor_free h j (X.weightBounds_arbitrary h j) i x

/-- Includes every rank greater than one. No hypothesis about a top line,
a chosen marking, or a model of the ambient bundle is used here. -/
theorem weightJump_vb (i : Fin (l+1)) : (subquotient (X.weight_le h j i)).VB :=
  fun x ↦ (X.weightJump_minor_free h j i x).2.vbAt

theorem weightJump_const (i : Fin (l+1)) (x y : (Z₁).ratPt) :
    X.weightJump h j i x = X.weightJump h j i y := by
  have := ret_ratPt_connected (Z₁)
  exact (rank_locally_constant (ρ := X.weightJump h j i)
    (fun z ↦ (X.weightJump_minor_free h j i z).2)).apply_eq_of_preconnectedSpace x y

/-! ## What remains global -/

namespace VBStrata
section Families
variable {Y : SchFT ℂ} {ι : Type} (M : ι → ModSh.{0,0,0} (HolSheaf Y.ratPt))
  (ρ : ι → Y.ratPt → ℕ) (hf : ∀ i x, (M i).FreeAt x (Fin (ρ i x)))

include hf in
theorem models_iff [IsProjective Y.π] [Smooth Y.π] [PreconnectedSpace Y.ratPt] :
    Nonempty (∀ i, Realization (M i)) ↔ ∀ i x, 1 < ρ i x → lineSpan (M i) x = ⊤ := by
  constructor
  · rintro ⟨A⟩ i x _
    exact analytic_span (A i).vb.fp (A i).bc x
  intro ha
  refine Classical.nonempty_pi.mpr fun i ↦ ?_
  have hv : (M i).VB := fun x ↦ (hf i x).vbAt
  suffices hg : ∀ x, lineSpan (M i) x = ⊤ by
    obtain ⟨P⟩ := (presentation_iff_lineSpan hv).mpr hg
    exact ⟨P.realize hv⟩
  intro x
  by_cases hx : 1 < ρ i x
  · exact ha i x hx
  obtain ⟨A⟩ := (Built.of_small (hf i) ⟨x,not_lt.mp hx⟩).model
  exact analytic_span A.vb.fp A.bc x

/-- A twist may vary both with the block and with the point. -/
def PointVanishing (x₀ : Y.ratPt) : Prop :=
  ∀ i, 1 < ρ i x₀ → ∀ x, ∃ L : HolLine Y.ratPt,
    Subsingleton ((vanishAt ((M i).twist L) x).mod.H 1)

include hf in
theorem big_of_vanishing [Smooth Y.π] [PreconnectedSpace Y.ratPt] (x₀ : Y.ratPt)
    (hv : PointVanishing M ρ x₀) : ∀ i x, 1 < ρ i x → lineSpan (M i) x = ⊤ := by
  intro i x hx
  have he := (rank_locally_constant (hf i)).apply_eq_of_preconnectedSpace x x₀
  obtain ⟨L,hL⟩ := hv i (he ▸ hx) x
  exact lineSpan_of_H1 (M := M i) (fun y ↦ (hf i y).vbAt) x L hL
end Families

section Adjacent
variable {Y : SchFT ℂ} {m : ℕ} {W : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
  {P : Fin (m+2) → W.Sub} (a : ∀ i : Fin (m+1), P i.succ ≤ P i.castSucc)
  (ρ : Fin (m+1) → Y.ratPt → ℕ)
  (hf : ∀ i x, (subquotient (a i)).FreeAt x (Fin (ρ i x)))
  [Smooth Y.π] [PreconnectedSpace Y.ratPt]
include hf

theorem adjacent_models_iff [IsProjective Y.π] :
    Nonempty (∀ i, Realization (subquotient (a i))) ↔ VBWindow.Big a ρ :=
  models_iff (Y := Y) (fun i ↦ subquotient (a i)) ρ hf

theorem adjacent_of_vanishing (x₀ : Y.ratPt)
    (hv : PointVanishing (Y := Y) (fun i ↦ subquotient (a i)) ρ x₀) : VBWindow.Big a ρ :=
  big_of_vanishing (Y := Y) (fun i ↦ subquotient (a i)) ρ hf x₀ hv
end Adjacent
end VBStrata

set_option backward.isDefEq.respectTransparency true
local notation "M₁" => fun i ↦ subquotient (X.weight_le h j i)

/-- For the nonfinal blocks alone there is no need for a rank-one terminal
step. The only obstruction to their simultaneous models is line generation
on the true higher-rank quotients. -/
theorem jump_models_iff :
    Nonempty (∀ i, Realization (subquotient (X.weight_le h j i))) ↔ X.LargeJumps h j := by
  have := ret_ratPt_connected (Z₁)
  have e := VBStrata.adjacent_models_iff (Y := Z₁) (m := l)
    (W := X.r.generalWeightBundle h X.T.B)
    (P := fun i : Fin (l+2) ↦ (𝒫₁) (j + (i.val : ℤ))) (X.weight_le h j) (X.weightJump h j)
    (fun i x ↦ (X.weightJump_minor_free h j i x).2)
  exact e

/-- One twist for each point of each large block suffices. The rank test
itself only has to be made at a single centre. -/
theorem largeJumps_of_jump_H1 (x₀ : (Z₁).ratPt)
    (hv : VBStrata.PointVanishing (Y := Z₁) (M₁) (X.weightJump h j) x₀) :
    X.LargeJumps h j := by
  have := ret_ratPt_connected (Z₁)
  have e := VBStrata.adjacent_of_vanishing (Y := Z₁) (m := l)
    (W := X.r.generalWeightBundle h X.T.B)
    (P := fun i : Fin (l+2) ↦ (𝒫₁) (j + (i.val : ℤ))) (X.weight_le h j) (X.weightJump h j)
    (fun i x ↦ (X.weightJump_minor_free h j i x).2) x₀ hv
  exact e

section ActualCuts
variable (ht : X.WeightTop h j)
local notation "hb₁" => X.weightBounds_arbitrary h j
local notation "T₁" => X.weightFlag h j (hb₁) ht
local notation "θ₁" => VBWindow.Square.active (X.windowVBSquare h j (hb₁) ht)
set_option backward.isDefEq.respectTransparency true

/-- Here only `WeightTop` and a cut test on the actual Higgs arrows remain.
No boundary or local freeness input is imposed on any graded piece. -/
theorem largeJumps_of_centre_cuts (x₀ : (Z₁).ratPt)
    (ha : VBHigher.Cuts (fun i ↦ 1 < X.weightJump h j i x₀)
      (VBHigher.Incoming (T₁) X.T.B.active_snc (θ₁)) (VBHigher.Outgoing (T₁) (θ₁))) :
    X.LargeJumps h j :=
  X.largeJumps_of_higgs_cuts h j (hb₁) ht fun a b hab hi ↦
    ha a b hab fun i hai hib ↦ hi i hai hib x₀
end ActualCuts

variable (hc : X.Strata h j) (ht : X.WeightTop h j)
local notation "hb₀" => X.weightBounds_of_strata h j hc
local notation "T₀" => X.weightFlag h j (hb₀) ht
local notation "θ₀" => VBWindow.Square.active (X.windowVBSquare h j (hb₀) ht)
set_option backward.isDefEq.respectTransparency true

/-- The additional global test is on the automatic Higgs arrows, not on
line generators or on algebraic models of the higher jumps. -/
theorem largeJumps_of_strata (ha : VBHigher.Cuts (fun i ↦ ∀ x, 1 < X.weightJump h j i x)
    (VBHigher.Incoming (T₀) X.T.B.active_snc (θ₀)) (VBHigher.Outgoing (T₀) (θ₀))) :
    X.LargeJumps h j :=
  X.largeJumps_of_higgs_cuts h j (hb₀) ht ha

#print axioms VBStrata.Noncollapse.independent
#print axioms VBStrata.noncollapse_of_frequently
#print axioms VBStrata.limitSpan_le
#print axioms VBStrata.noncollapse_of_independent
#print axioms VBStrata.of_punct
#print axioms VBStrata.weight_rep
#print axioms VBStrata.independent_of_readout
#print axioms VBStrata.analytic_readout
#print axioms VBStrata.not_bigO_of_power
#print axioms VBStrata.noncollapse_of_readout
#print axioms VBStrata.weight_limit
#print axioms VBStrata.weight_of_hol
#print axioms VBStrata.Columns.bound
#print axioms VBStrata.Separated.zero
#print axioms VBStrata.Separated.unique
#print axioms VBStrata.Separated.append
#print axioms VBStrata.solve_of_expansion
#print axioms VBStrata.hol_expansion
#print axioms VBStrata.RelativeAt.span
#print axioms VBStrata.RelativeAt.spec
#print axioms VBStrata.hol_solve
#print axioms VBStrata.punct_local
#print axioms VBStrata.extend_coefficients
#print axioms VBStrata.project_sum_iff
#print axioms VBStrata.relative_basis
#print axioms VBStrata.relative_freeAt
#print axioms chart_point_away
#print axioms bound_of_stepColumns
#print axioms stepColumns_iff
#print axioms stepTest_of_minor
#print axioms bound_of_stepTest
#print axioms bound_of_testAt
#print axioms pair_freeAt
#print axioms localStep_gauged
#print axioms upperColumns_gauged
#print axioms relative_pair_freeAt
#print axioms relative_jump_freeAt
#print axioms relative_jump_vb
#print axioms jump_freeAt
#print axioms jump_vb
#print axioms weightBounds_of_strata
#print axioms strata_vb
#print axioms largeJumps_of_strata
#print axioms interval_frame
#print axioms interval_split
#print axioms interval_minor_free
#print axioms interval_vb
#print axioms weightBounds_arbitrary
#print axioms weightJump_minor_free
#print axioms weightJump_vb
#print axioms weightJump_const
#print axioms VBStrata.models_iff
#print axioms VBStrata.big_of_vanishing
#print axioms VBStrata.adjacent_models_iff
#print axioms VBStrata.adjacent_of_vanishing
#print axioms jump_models_iff
#print axioms largeJumps_of_jump_H1
#print axioms largeJumps_of_centre_cuts
end Positive.Active.SelectedFrame.SectionModel
end
