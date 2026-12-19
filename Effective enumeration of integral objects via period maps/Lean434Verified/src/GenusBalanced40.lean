import DengSliceComparison
import DengCollarOrder
import DengGraphDeepChoice

/-! # Singular Griffiths powers on a projective SNC window

Use translated weights with a logarithmic translation penalty. Only the bounded
change of that penalty on chart overlaps is paid by a fixed projective twist.
The slice comparison then proves bigness of the original line. In particular,
normal unipotent monodromy already gives degree one, and a rational log gauge
gives a single clearing degree before any choice of a deep sheet.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
set_option autoImplicit false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

namespace Positive.Active.Deng.SatSingular.Translate
open private good_frame edgeUnit edge_data frame_product lns_product from DengSatSingular

section Peak
variable {Z : SchFT ℂ} [IsProjective Z.π]
attribute [local instance] IsProjective.isProper

/-- A difference of weights on one fixed line. -/
private def Paid (Z : SchFT ℂ) (b : Z.ratPt → ℝ) : Prop :=
  ∃ (B : Z.X.Line) (τ : Z.ratPt → ℝ),
    (∀ x, Good (frames (Z.holLine cxPt B)) τ x) ∧
    ∀ x, Good (frames (Z.holLine cxPt B)) (fun z ↦ τ z + b z) x

omit [IsProjective Z.π] in
private lemma Paid.cont {b : Z.ratPt → ℝ} (hb : Paid Z b) : Continuous b := by
  obtain ⟨B,τ,hτ,h⟩ := hb
  exact continuous_iff_continuousAt.mpr fun x ↦ by
    simpa only [add_sub_cancel_left] using (h x).diff (hτ x)

omit [IsProjective Z.π] in
private lemma Paid.add {b c : Z.ratPt → ℝ} (hb : Paid Z b) (hc : Paid Z c) :
    Paid Z (fun z ↦ b z + c z) := by
  obtain ⟨B,τ,hτ,h⟩ := hb
  obtain ⟨C,σ,hσ,g⟩ := hc
  refine ⟨B*C,fun z ↦ τ z + σ z,?_⟩
  rw [map_mul]
  exact ⟨fun z ↦ (hτ z).mul (hσ z),fun z ↦ ((h z).mul (g z)).congr (.of_forall fun _ ↦ by ring)⟩

omit [IsProjective Z.π] in
private lemma good_one (x : Z.ratPt) :
    Good (frames (Z.holLine cxPt (1 : Z.X.Line))) (fun _ ↦ 0) x := by
  rw [map_one]
  have hf : (frames (1 : HolLine Z.ratPt)).frame 1 x := ⟨1,LineBundle.regAt_one (HolSheaf Z.ratPt) x,map_one vals⟩
  exact (good_frame hf).congr (.of_forall fun _ ↦ by simp [lns])

private lemma separate (x y : Z.ratPt) (hne : y ≠ x) :
    ∃ b, Paid Z b ∧ b x = 0 ∧ (∀ z, b z ≤ 0) ∧ b y < 0 := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  obtain ⟨n,_,t,ht,hy,_,hx⟩ := hH.isAmple.exists_unitOpen_le
    (U := ⟨{x.val.support}ᶜ,(SFT.ratPt_closed x).isOpen_compl⟩) (x := y.val.support)
      (fun h ↦ hne (Z.support_injective h))
  obtain ⟨ι,_,s,hs⟩ := (hH.globallyGenerated.pow n).exists_generates
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let f := fun i ↦ vals ((Z.π.anHolMap cxPt).rawMap (s (e.symm i)))
  let a := vals ((Z.π.anHolMap cxPt).rawMap t)
  let g : Fin (Fintype.card ι + 1) → Z.ratPt → ℂ := Fin.cons a f
  let L := frames (Z.holLine cxPt (H^n))
  have ha (z) : a z ≠ 0 ↔ z.val.support ∈ Z.X.unitOpen t := by
    simp only [a,vals_hol,z.val.eval_ne_zero_iff,ht.mem_unitOpen]
  have hp (z) : GeneratesNear L f z := by
    obtain ⟨i,hi⟩ := hs.exists_isUnit z.val.support
    refine ⟨⟨e i,?_⟩,fun u hu j ↦ vals_section (holReg Z cxPt (hs.reg (e.symm j))) z u hu⟩
    simpa only [f,Equiv.symm_apply_apply,vals_hol,z.val.eval_ne_zero_iff] using hi
  have hq (z) : GeneratesNear L g z := by
    obtain ⟨⟨i,hi⟩,hr⟩ := hp z
    refine ⟨⟨i.succ,by simpa [g] using hi⟩,fun u hu j ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simpa [g,a] using vals_section (holReg Z cxPt ht) z u hu
    | succ j => simpa [g] using hr u hu j
  have eq (z) : fs g z = Real.log (‖a z‖ ^ 2 + ∑ i, ‖f i z‖ ^ 2) := by
    rw [fs,Fin.sum_univ_succ]; simp [g]
  have hpos (z) : 0 < ∑ i, ‖f i z‖ ^ 2 := by
    obtain ⟨i,hi⟩ := (hp z).1
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi)⟩
  refine ⟨fun z ↦ fs f z - fs g z,⟨H^n,fs g,fun z ↦ (hq z).good,fun z ↦
    (hp z).good.congr (.of_forall fun _ ↦ by ring)⟩,?_,?_,?_⟩
  · have hz : a x = 0 := by by_contra h; exact hx ((ha x).mp h) rfl
    dsimp only; rw [eq,hz]; simp [fs]
  · intro z
    dsimp only; rw [eq,sub_nonpos]
    exact Real.log_le_log (hpos z) (le_add_of_nonneg_left (sq_nonneg _))
  · dsimp only; rw [eq,sub_neg]
    exact Real.log_lt_log (hpos y) (lt_add_of_pos_left _ (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr ((ha y).mpr hy))))

private lemma peak (x : Z.ratPt) {U : Set Z.ratPt} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ b, Paid Z b ∧ b x = 0 ∧ ∀ z ∉ U, b z < 0 := by
  suffices ∃ b, Paid Z b ∧ b x = 0 ∧ (∀ z, b z ≤ 0) ∧ ∀ z ∈ Uᶜ, b z < 0 by
    obtain ⟨b,h,e,-,g⟩ := this
    exact ⟨b,h,e,g⟩
  apply ho.isClosed_compl.isCompact.induction_on
    (p := fun K ↦ ∃ b, Paid Z b ∧ b x = 0 ∧ (∀ z, b z ≤ 0) ∧ ∀ z ∈ K, b z < 0)
  · exact ⟨fun _ ↦ 0,⟨1,fun _ ↦ 0,good_one,fun z ↦ by simpa using good_one (Z := Z) z⟩,
      rfl,fun _ ↦ le_rfl,fun _ h ↦ h.elim⟩
  · rintro _ _ h ⟨b,hb,e,l,g⟩; exact ⟨b,hb,e,l,fun _ hz ↦ g _ (h hz)⟩
  · rintro _ _ ⟨b,hb,e,l,g⟩ ⟨c,hc,e',l',g'⟩
    refine ⟨_,hb.add hc,by simp [e,e'],fun z ↦ add_nonpos (l z) (l' z),fun z hz ↦ ?_⟩
    rcases hz with hz|hz
    · exact add_neg_of_neg_of_nonpos (g z hz) (l' z)
    · exact add_neg_of_nonpos_of_neg (l z) (g' z hz)
  · intro y hy
    obtain ⟨b,hb,e,l,g⟩ := separate x y (fun h ↦ hy (h.symm ▸ hx))
    exact ⟨{z | b z < 0},mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt hb.cont continuous_const).mem_nhds g),b,hb,e,l,fun _ hz ↦ hz⟩
end Peak

end Positive.Active.Deng.SatSingular.Translate

namespace Positive.Active.Deng.SatSingular
open Scheme.IdealSheafData
open private good_frame edgeUnit edge_data frame_product lns_product background from DengSatSingular
variable {Z : SchFT ℂ} {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ}

/-- Both signs in the same frame. No smooth extension is postulated on the divisor. -/
def TwoSided (D : Set Z.X) (A : Z.X.Line) (φ : Z.ratPt → ℝ) : Prop :=
  ∀ y : Z.ratPt, y.val.support ∈ D → ∃ f, (frames (Z.holLine cxPt A)).frame f y ∧
    ∀ a : Equation D y, Slow (away D y) a.radius (fun z ↦ Real.exp (φ z - lns (f z))) ∧
      Slow (away D y) a.radius (fun z ↦ Real.exp (-(φ z - lns (f z))))

/-- After spending one boundary section, the singularity is downward in every
frame, but never steeper than three times the log of any local equation.
The coefficient three is independent of the tensor exponent. -/
theorem TwoSided.polar (hs : TwoSided D A φ) (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    {n : ℕ} (hn : 0 < n) :
    ∃ ρ, (∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt (boundaryLine D * A^n))) ρ y) ∧
      ∀ y : Z.ratPt, y.val.support ∈ D → ∀ u, (frames (Z.holLine cxPt (boundaryLine D * A^n))).frame u y →
        Tendsto (fun z ↦ ρ z - lns (u z)) (away D y) atBot ∧
        ∀ a : Equation D y, ∃ C : ℝ, ∀ᶠ z in away D y, 3 * Real.log (a.radius z) - C ≤ ρ z - lns (u z) := by
  rw [map_mul,map_pow]
  obtain ⟨ht,hb⟩ := edge_data hd hc
  let t := vals (edgeUnit D).val
  refine ⟨fun z ↦ lns (t z) + (n:ℝ) * φ z,fun y hy ↦ (hi y hy).twist (ht y hy) n,?_⟩
  intro y hy u hu
  obtain ⟨f,hf,h⟩ := hs y hy
  obtain ⟨b,g,hg,he⟩ := hb y
  have hr := b.holAt_evalFn.continuousAt.tendsto.norm
  rw [b.evalFn_zero hd hy,norm_zero] at hr
  refine ⟨pole_of_slow hf hg (hr.mono_left nhdsWithin_le_nhds) (b.pos hd) he (h b).1 hn (good_frame hu),?_⟩
  intro a
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨C,hC,hbound⟩ := (h b).2 (n : ℝ)⁻¹ (inv_pos.mpr hn')
  obtain ⟨K,hK,hk⟩ := b.local_compare a
  let v := g * f ^ n
  have hv := (good_frame (frame_product hg hf n)).diff (good_frame hu)
  let L := lns (v y) - lns (u y) - 1
  have hl : ∀ᶠ z in 𝓝 y, L < lns (v z) - lns (u z) := hv.tendsto.eventually_const_lt (sub_one_lt _)
  refine ⟨3 * Real.log K + (n:ℝ) * Real.log C - L,?_⟩
  filter_upwards [b.pos hd,a.pos hd,he,hbound,hk.filter_mono nhdsWithin_le_nhds,
    hl.filter_mono nhdsWithin_le_nhds,((frames _).persist hg).filter_mono nhdsWithin_le_nhds,
    ((frames _).persist hf).filter_mono nhdsWithin_le_nhds] with z hz ha he' hle hk' hl' hg' hf'
  have hg₀ := (frames _).ne_zero hg'
  have ht₀ : t z ≠ 0 := by
    intro hz'
    change b.radius z = ‖t z‖ / ‖g z‖ at he'
    rw [he',hz',norm_zero,zero_div] at hz
    exact lt_irrefl _ hz
  have eq : lns (t z) = 2 * Real.log (b.radius z) + lns (g z) := by
    change b.radius z = ‖t z‖ / ‖g z‖ at he'
    rw [he',Real.log_div (norm_ne_zero_iff.mpr ht₀) (norm_ne_zero_iff.mpr hg₀),
      lns,lns,Real.log_pow,Real.log_pow]
    push_cast; ring
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp,Real.log_mul hC.ne' (Real.rpow_pos_of_pos hz _).ne',Real.log_rpow hz] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hn'.le
  rw [mul_add,← mul_assoc (n : ℝ) (-_),mul_neg (n : ℝ) (n : ℝ)⁻¹,mul_inv_cancel₀ hn'.ne'] at hmul
  have hka := Real.log_le_log ha hk'
  rw [Real.log_mul hK.ne' hz.ne'] at hka
  simp only [v,Pi.mul_apply,Pi.pow_apply,lns_product hg₀ ((frames _).ne_zero hf')] at hl'
  linarith only [hl',eq,hmul,hka]
end Positive.Active.Deng.SatSingular

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
namespace Positive.Active.Deng.SatSingular.Translate
open Scheme.IdealSheafData
open private good_frame edgeUnit edge_data frame_product lns_product background from DengSatSingular

section Glue
variable {X : Type} [TopologicalSpace X] [Plots X] {L : HolLine X} {x : X}

private lemma ramp_bounds (a : ℝ) : 0 ≤ ramp a ∧ a - 1 ≤ ramp a ∧ ramp a ≤ max 0 a := by
  have hn := ramp_support 0 a
  rw [ramp_zero le_rfl, Real.smoothTransition.zero_of_nonpos le_rfl] at hn
  have hp := ramp_support 1 a
  rw [Real.smoothTransition.one_of_one_le le_rfl] at hp
  have h1 := ramp_support 0 1
  rw [ramp_zero le_rfl, Real.smoothTransition.zero_of_nonpos le_rfl] at h1
  have ht := ramp_support a 0
  rw [ramp_zero le_rfl] at ht
  refine ⟨by linarith, by linarith, ?_⟩
  rcases le_total a 0 with h|h
  · rw [ramp_zero h]; exact le_max_left _ _
  · exact le_trans (by nlinarith [Real.smoothTransition.le_one a] : ramp a ≤ a) (le_max_right _ _)

private def Safe (L : HolLine X) (r : X → ℝ) (x : X) (a : ℝ) (f : X → ℝ) : Prop :=
  ((∀ᶠ z in 𝓝 x, Good (frames L) f z) ∧ ContinuousAt (fun z ↦ f z - r z) x) ∨
  ∀ᶠ z in 𝓝 x, f z - r z ≤ a

private lemma Safe.up {r f : X → ℝ} {a b : ℝ} (h : Safe L r x a f) (hab : a ≤ b) : Safe L r x b f :=
  h.imp_right fun h' ↦ h'.mono fun _ hz ↦ hz.trans hab

private lemma Safe.join {r f g : X → ℝ} {a : ℝ} (h : Safe L r x a f) (k : Safe L r x a g) :
    Safe L r x (a+3) (fun z ↦ g z + ramp (f z - g z)) := by
  have low (hf : ∀ᶠ z in 𝓝 x, f z - r z ≤ a+3) (hg : ∀ᶠ z in 𝓝 x, g z - r z ≤ a+3) :
      ∀ᶠ z in 𝓝 x, g z + ramp (f z - g z) - r z ≤ a+3 := by
    filter_upwards [hf,hg] with z hz hw
    have hr := (ramp_bounds (f z - g z)).2.2
    rcases le_max_iff.mp hr with hh|hh <;> linarith
  rcases h with ⟨hf,cf⟩ | hf <;> rcases k with ⟨hg,cg⟩ | hg
  · left
    refine ⟨(hf.and hg).mono fun _ h ↦ h.1.join h.2,?_⟩
    have ct := ramp_smooth.continuous.continuousAt.comp (cf.sub cg)
    exact (cg.add ct).congr (.of_forall fun z ↦ by simp only [Pi.add_apply,Pi.sub_apply,comp_apply,sub_sub_sub_cancel_right];ring)
  · by_cases h : a + 1 < f x - r x
    · have eq : (fun z ↦ g z + ramp (f z - g z)) =ᶠ[𝓝 x] (fun z ↦ f z + (ramp 1 - 1)) := by
        filter_upwards [hg,cf.tendsto.eventually_const_lt h] with z hz hz'
        rw [ramp_top (by linarith : 1 ≤ f z - g z)]; ring
      left; constructor
      · filter_upwards [hf,eq.eventuallyEq_nhds] with z hz he
        exact (hz.shift _).congr he.symm
      · exact (cf.add (continuousAt_const (y := ramp 1 - 1))).congr (eq.mono fun z he ↦ by simp only [Pi.add_apply]; dsimp only at he; rw [he]; ring)
    · right; apply low _ (hg.mono fun z hz ↦ by linarith)
      exact (cf.tendsto.eventually_lt_const (by linarith : f x - r x < a+3)).mono fun _ hz ↦ hz.le
  · by_cases h : a + 1 < g x - r x
    · have eq : (fun z ↦ g z + ramp (f z - g z)) =ᶠ[𝓝 x] g := by
        filter_upwards [hf,cg.tendsto.eventually_const_lt h] with z hz hz'
        rw [ramp_zero (by linarith : f z - g z ≤ 0),add_zero]
      left; constructor
      · filter_upwards [hg,eq.eventuallyEq_nhds] with z hz he
        exact hz.congr he.symm
      · exact cg.congr (eq.mono fun z he ↦ congrArg (· - r z) he.symm)
    · right; apply low (hf.mono fun z hz ↦ by linarith)
      exact (cg.tendsto.eventually_lt_const (by linarith : g x - r x < a+3)).mono fun _ hz ↦ hz.le
  · exact .inr (low (hf.mono fun _ hz ↦ by linarith) (hg.mono fun _ hz ↦ by linarith))

private lemma glue {E : Set X} (hE : IsCompact E) (L : HolLine X) (r C : X → ℝ)
    (hC : ∀ x ∈ E, 0 ≤ C x)
    (h : ∀ x ∈ E, ∃ f : X → ℝ, (∀ y ∈ E, Safe L r y (C y) f) ∧
      ∀ᶠ z in 𝓝[E] x, C z + 1 < f z - r z) :
    ∃ f : X → ℝ, ∀ x ∈ E, ∀ᶠ z in 𝓝 x, Good (frames L) f z := by
  classical
  choose! f hf hh using h
  obtain ⟨s,hs,hcov⟩ := hE.elim_nhds_subcover (fun x ↦ {z | z ∈ E → C z + 1 < f x z - r z})
    (fun x hx ↦ eventually_nhdsWithin_iff.mp (hh x hx))
  let m := 5 * s.card + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let R := fun z ↦ (m : ℝ) * r z
  have H (t : Finset X) (ht : t ⊆ s) : ∃ g : X → ℝ, ∀ x ∈ E,
      Safe (L^m) R x (m * C x + 3 * t.card) g ∧ ∀ i ∈ t, m * f i x - t.card ≤ g x := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨R,fun x hx ↦ ⟨.inr (.of_forall fun z ↦ ?_),by simp⟩⟩
      simp only [sub_self,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero]
      exact mul_nonneg hm'.le (hC x hx)
    | @insert i t hi ih =>
      obtain ⟨g,hg⟩ := ih (Finset.subset_insert _ _ |>.trans ht)
      refine ⟨fun z ↦ g z + ramp (m * f i z - g z),fun x hx ↦ ?_⟩
      obtain ⟨h₁,h₂⟩ := hg x hx
      have hk : Safe (L^m) R x (m * C x) (fun z ↦ m * f i z) := by
        rcases hf i (hs i (ht (Finset.mem_insert_self ..))) x hx with ⟨hp,hq⟩|hp
        · left; constructor
          · filter_upwards [hp] with z hz
            have he : Good (frames (1 : HolLine X)) (fun _ ↦ 0) z := by
              have h1 : (frames (1 : HolLine X)).frame 1 z := ⟨1,LineBundle.regAt_one (HolSheaf X) z,map_one vals⟩
              exact (good_frame h1).congr (.of_forall fun _ ↦ by simp [lns])
            simpa only [one_mul,zero_add] using he.mulPow hz m
          · exact ((continuousAt_const (y := (m : ℝ))).mul hq).congr (.of_forall fun z ↦ mul_sub _ _ _)
        · right; filter_upwards [hp] with z hz
          simpa only [R,mul_sub] using mul_le_mul_of_nonneg_left hz hm'.le
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add t.card 1,Nat.cast_one]
      refine ⟨((hk.up (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 3 * t.card))).join h₁).up
        (b := m * C x + 3 * ((t.card : ℝ) + 1)) (by linarith),fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith [(ramp_bounds (m * f j x - g x)).2.1]
      · linarith [h₂ j hj,(ramp_bounds (m * f i x - g x)).1]
  obtain ⟨g,hg⟩ := H s (Finset.Subset.refl _)
  refine ⟨fun z ↦ (m:ℝ)⁻¹ * g z,fun x hx ↦ ?_⟩
  obtain ⟨i,hi,hix⟩ := Set.mem_iUnion₂.mp (hcov hx)
  obtain ⟨hh',h''⟩ := hg x hx
  rcases hh' with ⟨h',-⟩|h'
  · exact h'.mono fun _ hz ↦ hz.of_pow hm
  · have ht := mul_lt_mul_of_pos_left (hix hx) hm'
    have he : (m : ℝ) = 5 * s.card + 1 := by simp [m]
    have ha := h'.self_of_nhds
    unfold R at ha
    exfalso; linarith [h'' i hi, Nat.cast_nonneg (α := ℝ) s.card]
end Glue
end Positive.Active.Deng.SatSingular.Translate

namespace Positive.Active.Deng.SatSingular.Translate
open Scheme.IdealSheafData
open private good_frame frame_product background from DengSatSingular

private theorem uniform {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {Y : Type} {l : Filter Y} {P : Y → X → Prop}
    (hu : ∀ x ∈ s, ∃ V ∈ 𝓝 x, ∀ᶠ t in l, ∀ y ∈ V, P t y) :
    ∀ᶠ t in l, ∀ y ∈ s, P t y := by
  apply hs.induction_on (p := fun u ↦ ∀ᶠ t in l, ∀ y ∈ u, P t y)
  · exact .of_forall fun _ _ h ↦ h.elim
  · intro a b hab hb; exact hb.mono fun _ ht y hy ↦ ht y (hab hy)
  · intro a b ha hb; filter_upwards [ha,hb] with t h₁ h₂ y hy
    exact hy.elim (h₁ y) (h₂ y)
  · intro x hx; obtain ⟨V,hV,hv⟩ := hu x hx
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hv⟩

private lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set Y}
    (hs : IsCompact s) {x : X} {P : X → Y → Prop}
    (h : ∀ y ∈ s, ∀ᶠ p : X × Y in 𝓝 (x,y), P p.1 p.2) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ s, P z y := by
  apply uniform hs
  intro y hy
  have ht := h y hy
  rw [nhds_prod_eq] at ht
  obtain ⟨u,hu,v,hv,hs'⟩ := mem_prod_iff.mp ht
  · refine ⟨v,hv,?_⟩; filter_upwards [hu] with z hz w hw
    exact hs' (show (z,w) ∈ u ×ˢ v from ⟨hz,hw⟩)

section Atlas
variable {Z : SchFT ℂ} {A B : Z.X.Line} {d : ℕ}

private lemma Paid.shift {b : Z.ratPt → ℝ} (h : Paid Z b) (a : ℝ) : Paid Z (fun z ↦ b z + a) := by
  obtain ⟨B,τ,hτ,hb⟩ := h
  exact ⟨B,τ,hτ,fun y ↦ ((hb y).shift a).congr (.of_forall fun _ ↦ add_assoc ..)⟩

private lemma combine {ι : Type} [Finite ι] (b : ι → Z.ratPt → ℝ) (hb : ∀ i, Paid Z (b i)) :
    ∃ (T : Z.X.Line) (τ : Z.ratPt → ℝ), (∀ x, Good (frames (Z.holLine cxPt T)) τ x) ∧
      ∀ i x, Good (frames (Z.holLine cxPt T)) (fun z ↦ τ z + b i z) x := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ (T : Z.X.Line) (τ : Z.ratPt → ℝ),
      (∀ x, Good (frames (Z.holLine cxPt T)) τ x) ∧
      ∀ i ∈ s, ∀ x, Good (frames (Z.holLine cxPt T)) (fun z ↦ τ z + b i z) x by
    simpa using this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨1,fun _ ↦ 0,good_one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,τ,ht,ha⟩ := ih
    obtain ⟨V,ν,hv,hb'⟩ := hb i
    refine ⟨T*V,fun z ↦ τ z + ν z,?_⟩
    rw [map_mul]; refine ⟨fun x ↦ (ht x).mul (hv x),fun j hj x ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ((ht x).mul (hb' x)).congr (.of_forall fun _ ↦ by ring)
    · exact ((ha j hj x).mul (hv x)).congr (.of_forall fun _ ↦ by ring)

private structure Box (Z : SchFT ℂ) (A B : Z.X.Line) (d : ℕ) where
  e : Chart Z.ratPt (Cn d)
  K : Set Z.ratPt
  closed : IsClosed K
  sub : K ⊆ e.source
  f : Z.ratPt → ℂ
  g : Z.ratPt → ℂ
  hf : ∀ x ∈ K, (frames (Z.holLine cxPt A)).frame f x
  hg : ∀ x ∈ K, (frames (Z.holLine cxPt B)).frame g x
  b : Z.ratPt → ℝ
  paid : Paid Z b
  pos : ∀ x, 0 < b x → x ∈ interior K

attribute [local instance] IsProjective.isProper
private lemma boxes [IsProjective Z.π] [Smooth Z.π] (hp : Numerical.Pure Z.π d) (A B : Z.X.Line) :
    ∃ (ι : Type) (_ : Finite ι) (p : ι → Box Z A B d), ∀ x, ∃ i, 0 < (p i).b x := by
  classical
  have H (x : Z.ratPt) : ∃ p : Box Z A B d, 0 < p.b x := by
    have he := Z.π.hasDim_an x
    rw [hp] at he
    obtain ⟨e,hx⟩ := he
    obtain ⟨f,hf⟩ := (frames (Z.holLine cxPt A)).cover x
    obtain ⟨g,hg⟩ := (frames (Z.holLine cxPt B)).cover x
    obtain ⟨K,hK,hc,hsub⟩ := exists_mem_nhds_isClosed_subset ((e.open_source.eventually_mem hx).and
      (((frames _).persist hf).and ((frames _).persist hg)))
    obtain ⟨b,hb,eq,neg⟩ := peak x isOpen_interior (mem_interior_iff_mem_nhds.mpr hK)
    have ht : ∃ a : ℝ, 0 < a ∧ ∀ z ∉ interior K, b z + a ≤ 0 := by
      by_cases h : (interior K)ᶜ.Nonempty
      · obtain ⟨y,hy,hm⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMaxOn h hb.cont.continuousOn
        exact ⟨-b y,neg_pos.mpr (neg y hy),fun z hz ↦ by linarith [show b z ≤ b y from hm hz]⟩
      · exact ⟨1,one_pos,fun z hz ↦ (h ⟨z,hz⟩).elim⟩
    obtain ⟨a,ha,hb'⟩ := ht
    exact ⟨⟨e,K,hc,fun _ hz ↦ (hsub hz).1,f,g,fun _ hz ↦ (hsub hz).2.1,fun _ hz ↦ (hsub hz).2.2,
      _,hb.shift a,fun z hz ↦ by by_contra hn;exact not_lt_of_ge (hb' z hn) hz⟩,by simpa [eq] using ha⟩
  choose p hp using H
  obtain ⟨s,-,hcov⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ {z | 0 < (p x).b z})
    (fun x _ ↦ (isOpen_lt continuous_const (p x).paid.cont).mem_nhds (hp x))
  refine ⟨↥s,inferInstance,fun i ↦ p i.val,fun x ↦ ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

private lemma lipschitz {X : Type} [TopologicalSpace X] [Plots X] {d m : ℕ}
    (e : Chart X (Cn d)) (g : Chart X (Cn m)) {x : X} (hx : x ∈ e.source) (hx' : x ∈ g.source) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p : X × X in 𝓝 (x,x), dist (g p.2) (g p.1) ≤ K * dist (e p.2) (e p.1) := by
  have hh : HolAt g (e.symm (e x)) := by rw [e.left_inv hx]; exact g.regAt hx'
  obtain ⟨K,U,hU,hk⟩ := (holAt_iff.mp (hh.comp (e.symm_regAt (e.map_source hx)))).hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  have ho := (e.open_source.eventually_mem hx).and ((e.regAt hx).continuousAt.tendsto.eventually hU)
  filter_upwards [continuousAt_fst.eventually ho,continuousAt_snd.eventually ho] with p hp hq
  have ht := hk.dist_le_mul _ hq.2 _ hp.2
  rw [comp_apply,comp_apply,e.left_inv hp.1,e.left_inv hq.1] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
end Atlas
end Positive.Active.Deng.SatSingular.Translate

namespace Positive.Active.Deng.SatSingular.Translate
open Scheme.IdealSheafData
open private good_frame frame_product background from DengSatSingular
variable {Z : SchFT ℂ} {D : Set Z.X} {A B : Z.X.Line} {d : ℕ}

private def cost (d : ℕ) : ℝ := 3 * (d:ℝ) + 1
private lemma cost_pos (d : ℕ) : 0 < cost d := by unfold cost; positivity

/-- A transverse displacement moves all zero coordinates, not the unit ones.
The log penalty wins against the polar bound even at a multiple crossing. -/
private theorem escape (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    {x : Z.ratPt} (hx : x.val.support ∈ D) (e : Chart Z.ratPt (Cn d)) (he : x ∈ e.source)
    {v : Z.ratPt → ℝ} (hl : ∀ a : Equation D x, ∃ C : ℝ,
      ∀ᶠ z in away D x, 3 * Real.log (a.radius z) - C ≤ v z)
    {U : Set Z.ratPt} (hu : U ∈ 𝓝 x) (R : ℝ) :
    ∃ y ∈ U, y.val.support ∉ D ∧ 0 < dist (e y) (e x) ∧
      R < v y - cost d * Real.log (dist (e y) (e x)) := by
  classical
  obtain ⟨a,m,c,hc,ha⟩ := snc_log_equation hd x
  obtain ⟨g,hxg,rfl',-⟩ := hc.exists_chart_subset Filter.univ_mem
  subst c
  have ed := HasDim.unique (show HasDim x m from ⟨g,hxg⟩) (show HasDim x d from ⟨e,he⟩)
  subst m
  obtain ⟨K,hK,hk⟩ := lipschitz g e hxg he
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨C,hC⟩ := hl a
  let w := fun t : ℝ ↦ fun i : Fin d ↦ if g x i = 0 then (t : ℂ) else g x i
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (g x)) := by
    apply tendsto_pi_nhds.mpr; intro i
    by_cases h : g x i = 0
    · simpa only [w,h,ite_true,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · simp only [w,ite_eq_right h]; exact tendsto_const_nhds
  let y := fun t ↦ g.symm (w t)
  have ht : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    have h := (g.symm_regAt (g.map_source hxg)).continuousAt.tendsto.comp hw
    rw [g.left_inv hxg] at h; exact h
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t ≤ ‖w t i‖ := by
    apply eventually_all.mpr; intro i
    by_cases h : g x i = 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [w,h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    · simp only [w,ite_eq_right h]
      exact ((gt_mem_nhds (norm_pos_iff.mpr h) : Set.Iio ‖g x i‖ ∈ 𝓝 (0:ℝ)) |>.filter_mono
        nhdsWithin_le_nhds).mono fun _ h' ↦ le_of_lt h'
  have heq : ∀ᶠ t in 𝓝[>] (0:ℝ), g (y t) = w t :=
    (hw.eventually (g.open_target.eventually_mem (g.map_source hxg))).mono fun _ h ↦ g.right_inv h
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), t ^ d ≤ a.radius (y t) := by
    filter_upwards [heq,hsmall,self_mem_nhdsWithin] with t ht hb (hp : 0 < t)
    rw [a.radius_eq_prod_norm ha,ht]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hp.le) (fun i _ ↦ hb i)
  have ho : ∀ᶠ t in 𝓝[>] (0:ℝ), (y t).val.support ∉ D := by
    filter_upwards [hr,ht.eventually (a.eventually_off_iff hd.isClosed),self_mem_nhdsWithin]
      with t hb h (hp : 0 < t)
    exact h.mpr (norm_pos_iff.mp ((pow_pos hp d).trans_le hb))
  have ht' : Tendsto y (𝓝[>] 0) (away D x) := tendsto_nhdsWithin_iff.mpr ⟨ht,ho⟩
  have h2 : Tendsto (fun t ↦ (x,y t)) (𝓝[>] 0) (𝓝 (x,x)) := tendsto_const_nhds.prodMk_nhds ht
  obtain ⟨t,hpos,hyt,hue,hy,hw',hr',hc',hk',hl'⟩ := (show ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < t ∧ y t ∈ U ∧ y t ∈ e.source ∧ (y t).val.support ∉ D ∧ g (y t) = w t ∧
      t ^ d ≤ a.radius (y t) ∧ 3 * Real.log (a.radius (y t)) - C ≤ v (y t) ∧
      dist (e (y t)) (e x) ≤ K * dist (g (y t)) (g x) ∧
      Real.log t < -R - C - cost d * Real.log K from
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and <| (ht.eventually hu).and <|
      (ht.eventually (e.open_source.eventually_mem he)).and <| ho.and <| heq.and <| hr.and <|
      (ht'.eventually hC).and <| (h2.eventually hk).and <| Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot _)).exists
  have hd' : 0 < dist (e (y t)) (e x) := dist_pos.mpr fun h ↦ hy (by
    have eq := congrArg e.symm h; rw [e.left_inv hue,e.left_inv he] at eq; rwa [eq])
  have hm : dist (g (y t)) (g x) ≤ t := by
    rw [hw',dist_eq_norm_sub,pi_norm_le_iff_of_nonneg hpos.le]
    intro i; by_cases h : g x i = 0
    · simp [w,h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    · simpa [w,h] using hpos.le
  have hk'' := Real.log_le_log hd' (hk'.trans (mul_le_mul_of_nonneg_left hm hK'.le))
  rw [Real.log_mul hK'.ne' hpos.ne'] at hk''
  have hlt := Real.log_le_log (pow_pos hpos d) hr'
  rw [Real.log_pow] at hlt
  have hq := mul_le_mul_of_nonneg_left hk'' (cost_pos d).le
  refine ⟨y t,hyt,hy,hd',?_⟩
  unfold cost at *
  linarith only [hc',hl',hlt,hq]

private def Box.delta (p : Box Z A B d) (x y : Z.ratPt) := dist (p.e y) (p.e x)
private lemma Box.cont (p : Box Z A B d) {x y : Z.ratPt} (hx : x ∈ p.K) (hy : y ∈ p.K) :
    ContinuousAt (fun q : Z.ratPt × Z.ratPt ↦ p.delta q.1 q.2) (x,y) :=
  ((p.e.regAt (p.sub hy)).continuousAt.comp (x := (x,y)) continuousAt_snd).dist
    ((p.e.regAt (p.sub hx)).continuousAt.comp (x := (x,y)) continuousAt_fst)

private def fee (k δ r : ℝ) := k * Real.log (max δ r)
private lemma fee_le {k δ a b K : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hK : 1 ≤ K) (h : a ≤ K*b) :
    fee k δ a ≤ fee k δ b + k * Real.log K := by
  have hp : 0 < max δ b := hδ.trans_le (le_max_left _ _)
  have he : max δ a ≤ max δ b * K := by
    rw [mul_comm]
    exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left hp.le hK))
      (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hK)))
  have ht := Real.log_le_log (hδ.trans_le (le_max_left _ _)) he
  rw [Real.log_mul hp.ne' (zero_lt_one.trans_le hK).ne'] at ht
  unfold fee; rw [← mul_add]; exact mul_le_mul_of_nonneg_left ht hk

attribute [local instance] IsProjective.isProper
variable {ι : Type} [Finite ι]

/-- The chart exchange loss is paid before choosing the marked power. -/
private lemma fixed [IsProjective Z.π] (p : ι → Box Z A B d) (hp : ∀ x, ∃ i, 0 < (p i).b x) :
    ∃ m : ℕ, ∀ i x, x ∈ (p i).K → x ∉ interior (p i).K → ∃ j, x ∈ interior (p j).K ∧
      ∀ᶠ q : Z.ratPt × Z.ratPt in 𝓝 (x,x), ∀ δ : ℝ, 0 < δ →
        m * (p i).b q.1 - fee (cost d) δ ((p i).delta q.1 q.2) + 7 <
        m * (p j).b q.1 - fee (cost d) δ ((p j).delta q.1 q.2) := by
  apply Eventually.exists (f := atTop)
  apply eventually_all.mpr; intro i
  let s := (p i).K ∩ (interior (p i).K)ᶜ
  suffices ∀ᶠ m : ℕ in atTop, ∀ x ∈ s, ∃ j, x ∈ interior (p j).K ∧
      ∀ᶠ q : Z.ratPt × Z.ratPt in 𝓝 (x,x), ∀ δ : ℝ, 0 < δ →
        m * (p i).b q.1 - fee (cost d) δ ((p i).delta q.1 q.2) + 7 <
        m * (p j).b q.1 - fee (cost d) δ ((p j).delta q.1 q.2) from
    this.mono fun _ h x hx hy ↦ h x ⟨hx,hy⟩
  apply uniform ((p i).closed.inter isOpen_interior.isClosed_compl).isCompact
  rintro x ⟨hx,hx'⟩
  obtain ⟨j,hj⟩ := hp x
  have hxj := (p j).pos x hj
  have ht : 0 < (p j).b x - (p i).b x := sub_pos.mpr ((le_of_not_gt (fun h ↦ hx' ((p i).pos x h))).trans_lt hj)
  let a := ((p j).b x - (p i).b x) / 2
  have ha : 0 < a := half_pos ht
  obtain ⟨K,hK,hk⟩ := lipschitz (p i).e (p j).e ((p i).sub hx) ((p j).sub (interior_subset hxj))
  have hv : ∀ᶠ q : Z.ratPt × Z.ratPt in 𝓝 (x,x),
      a < (p j).b q.1 - (p i).b q.1 ∧ (p j).delta q.1 q.2 ≤ K * (p i).delta q.1 q.2 :=
    (continuousAt_fst.eventually ((((p j).paid.cont.sub (p i).paid.cont).tendsto x).eventually_const_lt
      (show a < (p j).b x - (p i).b x from half_lt_self ht))).and hk
  obtain ⟨N,hN⟩ := exists_nat_gt ((7 + cost d * Real.log K) / a)
  have hne := (isOpen_interior.eventually_mem hxj).and
    ((continuous_id.prodMk continuous_id).continuousAt.eventually (eventually_eventually_nhds.mpr hv))
  refine ⟨_,hne,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm z hz
  refine ⟨j,hz.1,?_⟩
  filter_upwards [hz.2] with q hq δ hδ
  have h1 := (div_lt_iff₀ ha).mp (hN.trans_le (Nat.cast_le.mpr hm))
  have h2 := mul_le_mul_of_nonneg_left hq.1.le (Nat.cast_nonneg (α := ℝ) m)
  linarith only [h1,h2,fee_le (cost_pos d).le hδ hK hq.2]
end Positive.Active.Deng.SatSingular.Translate

namespace Positive.Active.Deng.SatSingular.Translate
open Scheme.IdealSheafData
open private good_frame frame_product background from DengSatSingular
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} {D : Set Z.X} {A B : Z.X.Line} {d m : ℕ} {ι : Type}
  {p : ι → Box Z A B d}

/-- A normalized score is the sum of a smooth frame correction at `x`, the
polar weight in that frame at `y`, and the penalized chart bonus. -/
private structure Data (p : ι → Box Z A B d) (D : Set Z.X) (m : ℕ) where
  hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D
  L : HolLine Z.ratPt
  f : ι → Z.ratPt → ℂ
  frame : ∀ i x, x ∈ (p i).K → (frames L).frame (f i) x
  r : Z.ratPt → ℝ
  cr : ∀ i x, x ∈ (p i).K → ContinuousAt (fun z ↦ lns (f i z) - r z) x
  ρ : Z.ratPt → ℝ
  good : ∀ x : Z.ratPt, x.val.support ∉ D → Good (frames L) ρ x
  pole : ∀ i x, x ∈ (p i).K → x.val.support ∈ D → Tendsto (fun z ↦ ρ z - lns (f i z)) (away D x) atBot
  lower : ∀ i x, x ∈ (p i).K → x.val.support ∈ D → ∀ a : Equation D x,
    ∃ C : ℝ, ∀ᶠ z in away D x, 3 * Real.log (a.radius z) - C ≤ ρ z - lns (f i z)
  cover : ∀ x, ∃ i, 0 < (p i).b x
  exchange : ∀ i x, x ∈ (p i).K → x ∉ interior (p i).K → ∃ j, x ∈ interior (p j).K ∧
      ∀ᶠ q : Z.ratPt × Z.ratPt in 𝓝 (x,x), ∀ δ : ℝ, 0 < δ →
        m * (p i).b q.1 - fee (cost d) δ ((p i).delta q.1 q.2) + 7 <
        m * (p j).b q.1 - fee (cost d) δ ((p j).delta q.1 q.2)

private def edge (D : Set Z.X) := {x : Z.ratPt | x.val.support ∈ D}
namespace Data
variable (a : Data p D m)
include a in
private lemma closed : IsClosed (edge D) := by
  exact a.hd.isClosed.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)

private def raw (i : ι) (δ : ℝ) (x y : Z.ratPt) :=
  ((m:ℝ) * (p i).b x - fee (cost d) δ ((p i).delta x y) + (lns (a.f i x) - a.r x)) +
    (a.ρ y - lns (a.f i y))

private lemma first (i : ι) {x y : Z.ratPt} (hx : x ∈ (p i).K) (hy : y ∈ (p i).K)
    {δ : ℝ} (hδ : 0 < max δ ((p i).delta x y)) :
    ContinuousAt (fun q : Z.ratPt × Z.ratPt ↦ ((m:ℝ) * (p i).b q.1 - fee (cost d) δ ((p i).delta q.1 q.2) +
      (lns (a.f i q.1) - a.r q.1))) (x,y) := by
  have ht := (continuousAt_const (y := cost d)).mul
    (((continuousAt_const (y := δ)).max ((p i).cont hx hy)).log hδ.ne')
  have hr := (a.cr i x hx).comp (x := (x,y)) continuousAt_fst
  exact (((continuousAt_const (y := (m:ℝ))).mul ((p i).paid.cont.continuousAt.comp
    (x := (x,y)) continuousAt_fst)).sub ht).add hr

private lemma cont (i : ι) {x y : Z.ratPt} (hx : x ∈ (p i).K) (hy : y ∈ (p i).K)
    {δ : ℝ} (hδ : 0 < max δ ((p i).delta x y)) (ho : y ∉ edge D) :
    ContinuousAt (fun q : Z.ratPt × Z.ratPt ↦ a.raw i δ q.1 q.2) (x,y) := by
  have hr := ((a.good y ho _ (a.frame i y hy)).1.continuousAt).comp (x := (x,y)) continuousAt_snd
  exact (a.first i hx hy hδ).add hr

private lemma upper (i : ι) {x y : Z.ratPt} (hx : x ∈ (p i).K) (hy : y ∈ (p i).K)
    {δ : ℝ} (hδ : 0 < max δ ((p i).delta x y)) {R : ℝ} (h : y ∉ edge D → a.raw i δ x y < R) :
    ∀ᶠ q : Z.ratPt × Z.ratPt in 𝓝 (x,y), q.2 ∉ edge D → a.raw i δ q.1 q.2 < R := by
  by_cases ho : y ∈ edge D
  · have hc := (a.first i hx hy hδ).tendsto.eventually_lt_const (lt_add_one _)
    have hb := (a.pole i y hy ho).eventually (eventually_lt_atBot (R -
      ((m:ℝ) * (p i).b x - fee (cost d) δ ((p i).delta x y) + (lns (a.f i x) - a.r x) + 1)))
    filter_upwards [hc,continuousAt_snd.eventually (eventually_nhdsWithin_iff.mp hb)] with q hq hq' hz
    exact add_lt_of_lt_sub_left (lt_of_lt_of_le (hq' hz) (sub_le_sub_left hq.le R))
  · exact ((a.cont i hx hy hδ ho).tendsto.eventually_lt_const (h ho)).mono fun _ h' _ ↦ h'

private lemma fringe [Finite ι] [IsProjective Z.π] : ∃ R : ℝ, 4 < R ∧
    ∀ i x y, x ∈ (p i).K → y ∈ (p i).K → y ∉ edge D → ∀ δ, 0 < δ →
      R < a.raw i δ x y → ¬ (x ∈ interior (p i).K ∧ y ∈ interior (p i).K) →
      ∃ j, x ∈ interior (p j).K ∧ y ∈ interior (p j).K ∧ a.raw i δ x y + 5 < a.raw j δ x y := by
  apply Eventually.exists (f := atTop)
  apply (eventually_gt_atTop (4:ℝ)).and
  apply eventually_all.mpr; intro i
  let K := (p i).K
  let P := fun (R : ℝ) (q : Z.ratPt × Z.ratPt) ↦ q.2 ∉ edge D → ∀ δ, 0 < δ →
    R < a.raw i δ q.1 q.2 → ¬ (q.1 ∈ interior K ∧ q.2 ∈ interior K) →
    ∃ j, q.1 ∈ interior (p j).K ∧ q.2 ∈ interior (p j).K ∧ a.raw i δ q.1 q.2 + 5 < a.raw j δ q.1 q.2
  suffices ∀ᶠ R in atTop, ∀ q ∈ K ×ˢ K, P R q from this.mono fun _ h x y hx hy ↦ h (x,y) ⟨hx,hy⟩
  apply uniform ((p i).closed.isCompact.prod (p i).closed.isCompact)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  by_cases he : y = x
  · subst y
    by_cases hi : x ∈ interior K
    · refine ⟨interior K ×ˢ interior K,(isOpen_interior.prod isOpen_interior).mem_nhds ⟨hi,hi⟩,?_⟩
      exact .of_forall fun _ _ h _ _ _ _ hn ↦ (hn h).elim
    obtain ⟨j,hj,hv⟩ := a.exchange i x hx hi
    have hc := (a.cr j x (interior_subset hj)).sub (a.cr i x hx)
    have ht := (hc.comp (x := (x,x)) continuousAt_fst).sub (hc.comp (x := (x,x)) continuousAt_snd)
    have hn := ht.tendsto.eventually_const_lt (show (-1:ℝ) < _ by simp)
    refine ⟨_,(hv.and hn).and ((isOpen_interior.prod isOpen_interior).eventually_mem ⟨hj,hj⟩),?_⟩
    refine .of_forall fun R q h _ δ hδ _ _ ↦ ⟨j,h.2.1,h.2.2,?_⟩
    have hh := h.1.2
    simp only [Pi.sub_apply,comp_apply] at hh
    unfold raw
    linarith only [h.1.1 δ hδ,hh]
  have hp : 0 < (p i).delta x y := dist_pos.mpr fun h ↦ he (by
    have he' := congrArg (p i).e.symm h
    rwa [(p i).e.left_inv ((p i).sub hy),(p i).e.left_inv ((p i).sub hx)] at he')
  have h := a.upper i hx hy (lt_of_lt_of_le hp (le_max_right (0:ℝ) _)) (fun _ ↦ lt_add_one _)
  refine ⟨_,h.and (((p i).cont hx hy).tendsto.eventually_const_lt hp),?_⟩
  filter_upwards [eventually_ge_atTop (a.raw i 0 x y + 1)] with R hR q hq ho δ hδ hl
  have hle : fee (cost d) 0 ((p i).delta q.1 q.2) ≤ fee (cost d) δ ((p i).delta q.1 q.2) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_lt_of_le hq.2 (le_max_right _ _))
      (max_le_max hδ.le le_rfl)) (cost_pos d).le
  have hb := (hq.1 ho).trans_le hR
  unfold raw at hb hl; exfalso; linarith only [hle,hb,hl]

private lemma large [IsProjective Z.π] (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ edge D,
    ∃ i y, x ∈ (p i).K ∧ y ∈ (p i).K ∧ y ∉ edge D ∧ R < a.raw i δ x y := by
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  apply (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
  apply uniform a.closed.isCompact
  intro x hx
  obtain ⟨i,hi⟩ := a.cover x
  have hu := isOpen_interior.mem_nhds ((p i).pos x hi)
  have hk := interior_subset ((p i).pos x hi)
  obtain ⟨y,hy,ho,hp,hv⟩ := escape a.hd hx (p i).e ((p i).sub hk) (a.lower i x hk hx) hu
    (R - (m * (p i).b x + (lns (a.f i x) - a.r x)))
  have hs : R < a.raw i 0 x y := by
    unfold raw fee Box.delta; rw [max_eq_right hp.le]; linarith
  have hc := (a.cont i hk (interior_subset hy) (lt_of_lt_of_le hp (le_max_right 0 _)) ho).tendsto.eventually_const_lt hs
  have hd := ((p i).cont hk (interior_subset hy)).tendsto.eventually_const_lt (half_lt_self hp)
  have ht : Tendsto (fun z ↦ (z,y)) (𝓝 x) (𝓝 (x,y)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨_,(show ∀ᶠ z in 𝓝 x, z ∈ interior (p i).K from hu).and (ht.eventually (hc.and hd)),?_⟩
  filter_upwards [((gt_mem_nhds (half_pos hp) : Set.Iio _ ∈ 𝓝 (0:ℝ)) |>.filter_mono nhdsWithin_le_nhds)] with δ hδ z hz
  refine ⟨i,y,interior_subset hz.1,interior_subset hy,ho,?_⟩
  have ht' : dist ((p i).e y) ((p i).e x) / 2 < (p i).delta z y := hz.2.2
  have hl : R < a.raw i 0 z y := hz.2.1
  unfold raw fee at hl ⊢
  rwa [max_eq_right (le_trans (le_of_lt hδ) ht'.le),← max_eq_right ((half_pos hp).trans ht').le]
end Data
end Positive.Active.Deng.SatSingular.Translate

namespace Positive.Active.Deng.SatSingular.Translate
open Scheme.IdealSheafData
open private good_frame frame_product background from DengSatSingular
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} {D : Set Z.X} {A B : Z.X.Line} {d m : ℕ} {ι : Type}
  {p : ι → Box Z A B d}
namespace Data
variable (a : Data p D m)

private def scores (δ : ℝ) (x : Z.ratPt) : Set ℝ :=
  {u | ∃ i y, x ∈ (p i).K ∧ y ∈ (p i).K ∧ y ∉ edge D ∧ a.raw i δ x y = u}

private lemma bounded [Finite ι] [IsProjective Z.π] {δ : ℝ} (hδ : 0 < δ) (x : Z.ratPt) :
    BddAbove (a.scores δ x) := by
  suffices ∀ᶠ R : ℝ in atTop, ∀ i, x ∈ (p i).K → ∀ y ∈ (p i).K, y ∉ edge D → a.raw i δ x y ≤ R by
    obtain ⟨R,hR⟩ := this.exists
    refine ⟨R,?_⟩
    rintro _ ⟨i,y,hx,hy,ho,rfl⟩; exact hR i hx y hy ho
  apply eventually_all.mpr; intro i
  by_cases hx : x ∈ (p i).K
  · suffices ∀ᶠ R : ℝ in atTop, ∀ y ∈ (p i).K, y ∉ edge D → a.raw i δ x y ≤ R from
      this.mono fun _ h _ ↦ h
    apply uniform (p i).closed.isCompact; intro y hy
    have h := a.upper i hx hy (hδ.trans_le (le_max_left _ _)) (fun _ ↦ lt_add_one _)
    have ht : Tendsto (fun z ↦ (x,z)) (𝓝 y) (𝓝 (x,y)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    refine ⟨_,ht.eventually h,?_⟩
    filter_upwards [eventually_ge_atTop (a.raw i δ x y + 1)] with R hR w hw ho
    exact (hw ho).le.trans hR
  · exact .of_forall fun _ h ↦ (hx h).elim

/-- The threshold sits strictly above every spurious chart limit and below
some genuine translate, with room for the smooth maximum. -/
private lemma threshold [Finite ι] [IsProjective Z.π] :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : Z.ratPt → ℝ, ∀ x ∈ edge D, 0 ≤ C x ∧
      (∀ i y, x ∈ (p i).K → y ∈ (p i).K → y ∉ edge D →
        ¬ (x ∈ interior (p i).K ∧ y ∈ interior (p i).K) → a.raw i δ x y < C x) ∧
      (∀ᶠ z in 𝓝[edge D] x, C z < C x + 1) ∧
      ∃ i y, x ∈ interior (p i).K ∧ y ∈ interior (p i).K ∧ y ∉ edge D ∧ C x + 2 < a.raw i δ x y := by
  obtain ⟨R,hR,hb⟩ := a.fringe
  obtain ⟨δ,hδ,hl⟩ := a.large (R+6)
  let S := fun x ↦ sSup (a.scores δ x)
  have hn (x) (hx : x ∈ edge D) : (a.scores δ x).Nonempty ∧ R+6 < S x := by
    obtain ⟨i,y,hx',hy,ho,h⟩ := hl x hx
    have ht : a.raw i δ x y ∈ a.scores δ x := ⟨i,y,hx',hy,ho,rfl⟩
    exact ⟨⟨_,ht⟩,h.trans_le (le_csSup (a.bounded hδ x) ht)⟩
  refine ⟨δ,hδ,fun x ↦ S x - 3,fun x hx ↦ ?_⟩
  obtain ⟨hne,hs⟩ := hn x hx
  have hbad (i) (y) (hx' : x ∈ (p i).K) (hy : y ∈ (p i).K) (ho : y ∉ edge D)
      (h : ¬ (x ∈ interior (p i).K ∧ y ∈ interior (p i).K)) : a.raw i δ x y < S x - 3 := by
    by_cases ht : R < a.raw i δ x y
    · obtain ⟨j,hj,hyj,hg⟩ := hb i x y hx' hy ho δ hδ ht h
      have hh : a.raw j δ x y ≤ S x := le_csSup (a.bounded hδ x)
        ⟨j,y,interior_subset hj,interior_subset hyj,ho,rfl⟩
      linarith
    · linarith
  refine ⟨by linarith,hbad,?_,?_⟩
  · have ht : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ (p i).K → ∀ y ∈ (p i).K,
        y ∉ edge D → a.raw i δ z y < S x + 1/2 := by
      apply eventually_all.mpr; intro i
      by_cases hi : x ∈ (p i).K
      · suffices ∀ᶠ z in 𝓝 x, ∀ y ∈ (p i).K, y ∉ edge D → a.raw i δ z y < S x + 1/2 from
          this.mono fun _ h _ ↦ h
        apply tube (p i).closed.isCompact; intro y hy
        refine a.upper i hi hy (hδ.trans_le (le_max_left _ _)) fun ho ↦ ?_
        have hh : a.raw i δ x y ≤ S x := le_csSup (a.bounded hδ x) ⟨i,y,hi,hy,ho,rfl⟩
        linarith
      · filter_upwards [(p i).closed.isOpen_compl.eventually_mem hi] with z hz h
        exact (hz h).elim
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz he
    have hle : S z ≤ S x + 1/2 := by
      apply csSup_le (hn z he).1
      rintro _ ⟨i,y,hi,hy,ho,rfl⟩; exact (hz i hi y hy ho).le
    linarith
  · obtain ⟨_,⟨i,y,hx',hy,ho,rfl⟩,hv⟩ := exists_lt_of_lt_csSup hne (show S x - 1 < S x from sub_one_lt _)
    have hg : x ∈ interior (p i).K ∧ y ∈ interior (p i).K := by
      by_contra h; linarith [hbad i y hx' hy ho h]
    exact ⟨i,y,hg.1,hg.2,ho,by linarith⟩

private def move (i : ι) (v : Cn d) (z : Z.ratPt) := (p i).e.symm ((p i).e z + v)
private def valid (i : ι) (v : Cn d) (z : Z.ratPt) := z ∈ interior (p i).K ∧
  (p i).e z + v ∈ (p i).e.target ∧ move (p := p) i v z ∈ interior (p i).K ∧ move (p := p) i v z ∉ edge D

include a in
private lemma valid_open (i : ι) (v : Cn d) {x : Z.ratPt} (h : valid (p := p) (D := D) i v x) :
    HolAt (move (p := p) i v) x ∧ ∀ᶠ z in 𝓝 x, valid (p := p) (D := D) i v z := by
  have he := ((p i).e.regAt ((p i).sub (interior_subset h.1))).add (regAt_const (c := v))
  have ht : HolAt (move (p := p) i v) x := ((p i).e.symm_regAt h.2.1).comp (f := fun z ↦ (p i).e z + v) he
  exact ⟨ht,(isOpen_interior.eventually_mem h.1).and <|
    (he.continuousAt.eventually ((p i).e.open_target.eventually_mem h.2.1)).and <|
    ht.continuousAt.eventually ((isOpen_interior.eventually_mem h.2.2.1).and
      (a.closed.isOpen_compl.eventually_mem h.2.2.2))⟩

private lemma pull (i : ι) {u : Z.ratPt → Z.ratPt} {x : Z.ratPt} (hu : HolAt u x)
    (hx : x ∈ (p i).K) (hy : u x ∈ (p i).K) (ho : u x ∉ edge D) :
    Good (frames a.L) (fun z ↦ lns (a.f i z) + (a.ρ (u z) - lns (a.f i (u z)))) x := by
  intro g hg
  obtain ⟨hs,hc⟩ := a.good (u x) ho _ (a.frame i _ hy)
  obtain ⟨ht,hd⟩ := good_frame (a.frame i x hx) g hg
  constructor
  · exact ((hs.comp hu.smoothAt).add ht).congr (.of_forall fun z ↦ by simp only [comp_apply]; ring)
  · intro γ hγ h₀; subst x
    exact ((hc (u ∘ γ) (hu.comp hγ) rfl).add (hd γ hγ rfl)).congr (.of_forall fun _ ↦ by
      simp only [comp_apply]; ring)
end Data
end Positive.Active.Deng.SatSingular.Translate

namespace Positive.Active.Deng.SatSingular.Translate
open Scheme.IdealSheafData
open private good_frame frame_product background from DengSatSingular
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} {D : Set Z.X} {A B : Z.X.Line} {d m : ℕ} {ι : Type}
  {p : ι → Box Z A B d}
namespace Data
variable (a : Data p D m)
open scoped Classical

private lemma at_pair (i : ι) (v : Cn d) {x y : Z.ratPt} (hx : x ∈ interior (p i).K)
    (hy : y ∈ interior (p i).K) (ho : y ∉ edge D) (h : (p i).e y = (p i).e x + v) :
    valid (p := p) (D := D) i v x ∧ move (p := p) i v x = y := by
  have h' := (p i).sub (interior_subset hy)
  have he : move (p := p) i v x = y := by unfold move; rw [← h,(p i).e.left_inv h']
  exact ⟨⟨hx,h ▸ (p i).e.map_source h',he.symm ▸ hy,he.symm ▸ ho⟩,he⟩

private def piece (τ : Z.ratPt → ℝ) (δ : ℝ) (i : ι) (v : Cn d) (x : Z.ratPt) :=
  τ x + a.r x + (if valid (p := p) (D := D) i v x then a.raw i δ x (move (p := p) i v x) else 0)

private lemma invalid [IsProjective Z.π] {δ : ℝ} (hδ : 0 < δ) (i : ι) (v : Cn d)
    {x : Z.ratPt} (hn : ¬ valid (p := p) (D := D) i v x) {C : ℝ}
    (hbad : ∀ y, x ∈ (p i).K → y ∈ (p i).K → y ∉ edge D →
      ¬ (x ∈ interior (p i).K ∧ y ∈ interior (p i).K) → a.raw i δ x y < C) :
    ∀ᶠ z in 𝓝 x, valid (p := p) (D := D) i v z → a.raw i δ z (move (p := p) i v z) < C := by
  by_cases hx : x ∈ (p i).K
  · have ht : ∀ᶠ z in 𝓝 x, ∀ y ∈ (p i).K, (p i).e y = (p i).e z + v → y ∉ edge D →
        a.raw i δ z y < C := by
      apply tube (p i).closed.isCompact; intro y hy
      by_cases he : (p i).e y = (p i).e x + v
      · have h := a.upper i hx hy (hδ.trans_le (le_max_left _ _))
          (fun ho ↦ hbad y hx hy ho (fun h ↦ hn (at_pair i v h.1 h.2 ho he).1))
        exact h.mono fun _ hz _ ↦ hz
      · have hc := ((p i).e.regAt ((p i).sub hy)).continuousAt.comp (x := (x,y)) continuousAt_snd
        have hd := (((p i).e.regAt ((p i).sub hx)).continuousAt.comp (x := (x,y)) continuousAt_fst).add
          (continuousAt_const (y := v))
        have h := (hc.sub hd).eventually_ne (sub_ne_zero.mpr he)
        filter_upwards [h] with q hq he'
        exact (hq (sub_eq_zero.mpr he')).elim
    filter_upwards [ht] with z hz hv
    exact hz _ (interior_subset hv.2.2.1) ((p i).e.right_inv hv.2.1) hv.2.2.2
  · filter_upwards [(p i).closed.isOpen_compl.eventually_mem hx] with z hz hv
    exact (hz (interior_subset hv.1)).elim

private lemma regularize [Finite ι] [IsProjective Z.π] (T : HolLine Z.ratPt) (τ : Z.ratPt → ℝ)
    (ht : ∀ i x, Good (frames T) (fun z ↦ τ z + m * (p i).b z) x) :
    ∃ ψ, ∀ x ∈ edge D, ∀ᶠ z in 𝓝 x, Good (frames (T * a.L)) ψ z := by
  obtain ⟨δ,hδ,C,hC⟩ := a.threshold
  let r := fun z ↦ τ z + a.r z
  have main (i) (v : Cn d) (x) (hx : valid (p := p) (D := D) i v x) :
      (∀ᶠ z in 𝓝 x, Good (frames (T * a.L)) (a.piece τ δ i v) z) ∧
      ContinuousAt (fun z ↦ a.piece τ δ i v z - r z) x := by
    obtain ⟨hu,hv⟩ := a.valid_open i v hx
    let u := move (p := p) i v
    constructor
    · filter_upwards [hv] with z hz
      obtain ⟨huz,hvz⟩ := a.valid_open i v hz
      have hp := a.pull i huz (interior_subset hz.1) (interior_subset hz.2.2.1) hz.2.2.2
      refine (((ht i z).mul hp).shift (-fee (cost d) δ ‖v‖)).congr ?_
      filter_upwards [hvz] with w hw
      have hd : (p i).delta w (move (p := p) i v w) = ‖v‖ := by
        unfold Box.delta move; rw [(p i).e.right_inv hw.2.1,dist_eq_norm_sub,add_sub_cancel_left]
      simp only [piece,ite_eq_left hw,raw,hd]; ring
    · have hc := a.cont i (interior_subset hx.1) (interior_subset hx.2.2.1)
        (hδ.trans_le (le_max_left _ _)) hx.2.2.2
      have he : Tendsto (fun z ↦ (z,u z)) (𝓝 x) (𝓝 (x,u x)) := tendsto_id.prodMk_nhds hu.continuousAt.tendsto
      have hh : ContinuousAt (fun z ↦ a.raw i δ z (u z)) x := hc.tendsto.comp he
      apply hh.congr
      filter_upwards [hv] with z hz
      simp only [u,piece,ite_eq_left hz,r,add_sub_cancel_left]
  apply glue a.closed.isCompact _ r C (fun x hx ↦ (hC x hx).1)
  intro x hx
  obtain ⟨_,_,hc,i,y,hx',hy,ho,hh⟩ := hC x hx
  let v := (p i).e y - (p i).e x
  obtain ⟨hv,he⟩ := at_pair i v hx' hy ho (by unfold v; abel)
  refine ⟨a.piece τ δ i v,fun z hz ↦ ?_,?_⟩
  · by_cases h : valid (p := p) (D := D) i v z
    · exact .inl (main i v z h)
    · right
      filter_upwards [a.invalid hδ i v h ((hC z hz).2.1 i)] with w hw
      simp only [piece,r,add_sub_cancel_left]
      split
      · exact (hw ‹_›).le
      · exact (hC z hz).1
  · have ht : C x + 2 < a.piece τ δ i v x - r x := by
      simpa only [piece,ite_eq_left hv,he,r,add_sub_cancel_left] using hh
    filter_upwards [hc,((main i v x hv).2.tendsto.eventually_const_lt ht).filter_mono nhdsWithin_le_nhds]
      with z hz hz'
    linarith
end Data
end Positive.Active.Deng.SatSingular.Translate

namespace Positive.Active.Deng.SatSingular
open Scheme.IdealSheafData Translate
open private good_frame frame_product background from DengSatSingular
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
  {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ}

/-- A single twist, chosen before `n`, gives semipositive smooth weights on
neighbourhoods of the entire SNC boundary. The weight on the complement may
be singular at every boundary point. -/
theorem TwoSided.fixed_edge (hs : TwoSided D A φ) (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (hi : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y) :
    ∃ T : Z.X.Line, ∀ n : ℕ, 0 < n → ∃ (U : Set Z.ratPt) (ψ : Z.ratPt → ℝ), IsOpen U ∧
      (∀ y : Z.ratPt, y.val.support ∈ D → y ∈ U) ∧
      ∀ y ∈ U, Good (frames (Z.holLine cxPt (T * A^n))) ψ y := by
  obtain ⟨d,hp⟩ := Numerical.exists_pure Z.π
  obtain ⟨ι,hfin,p,hp'⟩ := boxes hp A (boundaryLine D)
  obtain ⟨m,hm⟩ := fixed p hp'
  obtain ⟨T,τ,_,ht⟩ := combine (fun i ↦ (p i).b) (fun i ↦ (p i).paid)
  let τ' := fun z ↦ (m:ℝ) * τ z
  have ht' (i) (x) : Good (frames (Z.holLine cxPt (T^m))) (fun z ↦ τ' z + m * (p i).b z) x := by
    have h := (good_one (Z := Z) x).mulPow (ht i x) m
    rw [map_one,one_mul,← map_pow] at h
    exact h.congr (.of_forall fun z ↦ by unfold τ'; ring)
  refine ⟨T^m * boundaryLine D,fun n hn ↦ ?_⟩
  obtain ⟨ρ,hρ,hpole⟩ := hs.polar hd.isClosed hd.isCartier hi hn
  let L := Z.holLine cxPt (boundaryLine D * A^n)
  let f := fun i ↦ (p i).g * (p i).f ^ n
  have hf (i) (x) (hx : x ∈ (p i).K) : (frames L).frame (f i) x := by
    unfold L; rw [map_mul,map_pow]; exact frame_product ((p i).hg _ hx) ((p i).hf _ hx) n
  obtain ⟨B,σ,ν,hσ,hν⟩ := background (boundaryLine D * A^n)
  have hcont (i) (x) (hx : x ∈ (p i).K) : ContinuousAt (fun z ↦ lns (f i z) - (ν z - σ z)) x := by
    have hv := hν x
    rw [map_mul] at hv
    exact (((hσ x).mul (good_frame (hf i x hx))).diff hv).congr (.of_forall fun z ↦ by ring)
  let a : Translate.Data p D m := ⟨hd,L,f,hf,fun z ↦ ν z - σ z,hcont,ρ,hρ,
    fun i x hx h ↦ (hpole x h _ (hf i x hx)).1,fun i x hx h ↦ (hpole x h _ (hf i x hx)).2,hp',hm⟩
  obtain ⟨ψ,hψ⟩ := a.regularize (Z.holLine cxPt (T^m)) τ' ht'
  rw [mul_assoc,map_mul]
  exact ⟨interior {y | Good (frames (Z.holLine cxPt (T^m) * L)) ψ y},ψ,isOpen_interior,
    fun y hy ↦ mem_interior_iff_mem_nhds.mpr (hψ y hy),fun _ hy ↦ interior_subset hy⟩
end Positive.Active.Deng.SatSingular

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
open Deng.SmoothMetric
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option maxHeartbeats 5000000
open Scheme.IdealSheafData Analytic.Form Deng.SatSingular
open scoped ContDiff

namespace SelectedFrame
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] discreteGL discreteGL_spec IsProjective.isProper
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
namespace GriffithsPatch
variable {d : ℕ} {A : W.T.X.Line}
open private good_graph slow_power from DengVolumeBridge
local notation "Ω" => Off W.edge
local notation "wt" => baseWeight h W

/-- The actual graph weight retains both subpower estimates of the marking. -/
theorem BalancedPower.twoSided (ha : BalancedPower h W d A) :
    ∃ φ, (∀ y : W.T.ratPt, y.val.support ∉ W.edge → Good (frames (W.T.holLine cxPt A)) φ y) ∧
      TwoSided W.edge A φ := by
  classical
  obtain ⟨g,hg⟩ := ha
  let φ := fun y : W.T.ratPt => if hy : y.val.support ∉ W.edge then
    -Real.log ((‖g ⟨y,hy⟩‖ * wt ⟨y,hy⟩ ^ d) ^ 2) else 0
  have hw (p : Ω) : φ p.val = -Real.log ((‖g p‖ * wt p ^ d) ^ 2) := dite_eq_left p.property
  refine ⟨φ,good_graph h W hg hw,fun y hy => ?_⟩
  obtain ⟨U,u,v,ho,hyU,hu,hv,hlen,hinv⟩ := hg y
  refine ⟨vals u.val,⟨u,hu _ hyU,rfl⟩,fun a => ?_⟩
  have hr : Set.range (fun p : Ω => p.val) ∈ away W.edge y :=
    mem_of_superset self_mem_nhdsWithin fun z hz => ⟨⟨z,hz⟩,rfl⟩
  have hl (p : Ω) : 0 < MetricCocycle.length (wt ^ d) v p :=
    mul_pos (norm_pos_iff.mpr (vals_ne v p)) (pow_pos (baseWeight_pos h W p) d)
  have e : ∀ᶠ p in punct W.edge y, Real.exp (φ p.val - lns (vals u.val p.val)) =
      (MetricCocycle.length (wt ^ d) v p)⁻¹ ^ 2 := by
    filter_upwards [(punct_nhds _ _).eventually (ho.eventually_mem hyU)] with p hp
    have he := pow_pos (mul_pos (norm_pos_iff.mpr (hg.ne p)) (pow_pos (baseWeight_pos h W p) d)) 2
    have hu' := pow_pos (norm_pos_iff.mpr (vals_ne u p.val)) 2
    rw [hw,Real.exp_sub,Real.exp_neg,Real.exp_log he,lns,Real.exp_log hu',
      MetricCocycle.length,(hv p hp).2,norm_mul,Pi.pow_apply,div_eq_mul_inv,← mul_inv,
      ← mul_pow,mul_right_comm,inv_pow]
  constructor
  · apply (Slow.comap_iff_of_mem hr _ _).mpr
    exact (slow_power W hy a (fun p => inv_pos.mpr (hl p)) (hinv y hyU hy a) 2).mono
      (e.mono fun _ h' => le_of_eq h')
  · apply (Slow.comap_iff_of_mem hr _ _).mpr
    apply (slow_power W hy a hl (hlen y hyU hy a) 2).mono
    filter_upwards [e] with p hp
    rw [Function.comp_apply,Real.exp_neg,hp,inv_pow,inv_inv]

/-- No smooth marked extension, nefness or boundary generation hypothesis. -/
theorem BalancedPower.fixed_edge (ha : BalancedPower h W d A) :
    ∃ T : W.T.X.Line, ∀ n : ℕ, 0 < n → HasEdgeMetric W (T * A^n) := by
  obtain ⟨φ,hi,hs⟩ := ha.twoSided h W
  exact hs.fixed_edge W.snc hi

/-- The fixed cost can be absorbed in the slice comparison in all dimensions. -/
theorem BalancedPower.big (ha : BalancedPower h W d A) (hd : 0 < d) : Big A := by
  obtain ⟨T,ht⟩ := ha.fixed_edge h W
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_big_from_edge h W T)
  have hn : 0 < N+1 := Nat.succ_pos _
  have hle : N ≤ d * (N+1) := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hd)
  exact (hN _ hle _ (ha.powers h W (N+1)) (ht _ hn)).of_pow hn

/-- A genuine rational two-sided log gauge suffices to produce a big marking. -/
theorem RationalBaseEstimate.exists_balanced_big (hg : RationalBaseEstimate h W) :
    ∃ (d : ℕ) (A : W.T.X.Line), 0 < d ∧ BalancedPower h W d A ∧ Big A := by
  obtain ⟨d,A,hd,ha⟩ := hg.exists_balanced h W
  exact ⟨d,A,hd,ha,ha.big h W hd⟩

#print axioms Deng.SatSingular.TwoSided.fixed_edge
#print axioms BalancedPower.big
#print axioms RationalBaseEstimate.exists_balanced_big
end GriffithsPatch

namespace Restriction
open GriffithsPatch
open private reduce_graph_power from DengGraphDeepChoice
attribute [local instance] top SheetModel.integral SheetModel.smooth SheetModel.proj

/-- On actual unipotent normal boxes, no clearing of the first power is needed.
The rank and logarithmic estimates come from the marked period data. -/
theorem exists_balanced_big_of_unipotentAxes
    {e : ℕ} {a : Cn e ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}
    (hu : r.UnipotentBaseBoxes h a W) :
    ∃ A : W.T.X.Line, BalancedPower h W 1 A ∧ Big A := by
  have hg := r.rationalBaseEstimate_of_unipotentAxes h a W hu
  obtain ⟨N,hN,-⟩ := baseFamily h W (hg.estimate h W)
  have ha := r.balanced_of_unipotentAxes h a W hu (hN 1)
  exact ⟨N 1,ha,ha.big h W one_pos⟩

/-- The singular version of the deep reduction, with one fixed base marking.
The remaining boundary test refers only to the chosen sheet, not the base. -/
theorem graphDeep_rational (hg : RationalBaseEstimate h W) :
    ∃ (d : ℕ) (A : W.T.X.Line), 0 < d ∧ BalancedPower h W d A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → Even (d*k) → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
          r.GraphReduction h W (d*k) start T ∧
          (r.GraphBoundary h W T.B → r.GraphDeepChoice h W (d*k) start T) := by
  obtain ⟨d,A,hd,ha,hb⟩ := hg.exists_balanced_big h W
  refine ⟨d,A,hd,ha,hb,fun k hk he start ↦ ?_⟩
  obtain ⟨T,Q⟩ := reduce_graph_power r h W hd ha hb k hk he start
  exact ⟨T,Q,Q.with_boundary⟩

#print axioms exists_balanced_big_of_unipotentAxes
#print axioms graphDeep_rational
end Restriction
end SelectedFrame
end Positive.Active
