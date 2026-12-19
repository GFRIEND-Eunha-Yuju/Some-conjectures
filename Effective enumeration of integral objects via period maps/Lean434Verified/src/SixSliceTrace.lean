import SixLocalAnalytic
import OAI.NumberTheory.Transcendence.Geo.An.IntegralFunction

/-!
# §6. The trace across a branched finite projection

Work with *all* sheets of a finite projection, including sheets at other
points of the special fibre. Off the cut their sum is locally holomorphic.
The sum extends across the cut, respects ideals pulled back from the base,
and for integral global functions is a polynomial on affine space.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Set Topology Filter IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Q478.Res.Glue.FibreNerve
open Positive.Active Positive.PathGeneration Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000

namespace Positive.TheoremSix.SliceTrace

variable {T : Type} [TopologicalSpace T] [Plots T] [T2Space T] {k : ℕ}
  {f : T → Cn k} {cut : Cn k → ℂ}

structure Projection (f : T → Cn k) (cut : Cn k → ℂ) : Prop where
  closed : IsClosedMap f
  finite : ∀ b, (f ⁻¹' {b}).Finite
  hol : ∀ z, HolAt f z
  good : ∀ z, cut (f z) ≠ 0 → HolIsoAt f z
  analytic : ∀ b, AnalyticAt ℂ cut b
  large : HolLarge {b | cut b ≠ 0}

abbrev Fiber (f : T → Cn k) (b : Cn k) := {x : T // f x = b}

omit [TopologicalSpace T] [Plots T] [T2Space T] in
def total (f : T → Cn k) (u : T → ℂ) (b : Cn k) : ℂ := ∑ᶠ x : Fiber f b, u x

namespace Projection
variable (P : Projection f cut)
include P

/-- Inverse germs at *all* points of a good fibre give a common local enumeration. -/
private theorem sheets {b : Cn k} (hb : cut b ≠ 0) :
    ∃ g : Fiber f b → Cn k → T, (∀ i, HolAt (g i) b) ∧ (∀ i, g i b = i.val) ∧
      ∀ᶠ c in 𝓝 b, ∃ e : Fiber f b ≃ Fiber f c, ∀ i, g i c = (e i).val := by
  have : Finite (Fiber f b) := P.finite b
  have inv (i : Fiber f b) : ∃ u : Cn k → T, HolAt u b ∧ u b = i.val ∧
      (∀ᶠ z in 𝓝 i.val, u (f z) = z) ∧ (∀ᶠ c in 𝓝 b, f (u c) = c) := by
    obtain ⟨u,hu,hl,hr⟩ := (P.good i.val (by rw [i.property]; exact hb)).exists_inverse
    have eq : u (f i.val) = i.val := hl.self_of_nhds
    rw [i.property] at hu eq hr
    exact ⟨u,hu,eq,hl,hr⟩
  choose g hg h0 hl hr using inv
  have inj : ∀ᶠ c in 𝓝 b, Function.Injective (fun i ↦ g i c) := by
    suffices h : ∀ᶠ c in 𝓝 b, ∀ i j, g i c = g j c → i = j from h.mono fun _ a _ _ ↦ a _ _
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact .of_forall fun _ _ ↦ hij
    by_contra! hn
    have heq := tendsto_nhds_unique_of_frequently_eq (hg i).continuousAt.tendsto
      (hg j).continuousAt.tendsto (hn.mono fun _ h ↦ h.1)
    exact hij (Subtype.ext (by rw [← h0 i, ← h0 j]; exact heq))
  have sur := P.closed.eventually_nhds_fiber (p := fun z ↦ ∃ i, g i (f z) = z) b
    (fun z hz ↦ (hl ⟨z,hz⟩).mono fun _ h ↦ ⟨_,h⟩)
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [eventually_all.mpr hr,inj,sur] with c h1 h2 h3
  let a (i : Fiber f b) : Fiber f c := ⟨g i c,h1 i⟩
  have bij : Function.Bijective a := by
    refine ⟨fun _ _ h ↦ h2 (congrArg Subtype.val h),fun z ↦ ?_⟩
    obtain ⟨i,hi⟩ := h3 z.val z.property
    rw [z.property] at hi
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨Equiv.ofBijective a bij, fun _ ↦ rfl⟩

private theorem degree : ∃ d : ℕ, ∀ b, cut b ≠ 0 → Nat.card (Fiber f b) = d := by
  have h : ContinuousOn (fun b ↦ Nat.card (Fiber f b)) {b | cut b ≠ 0} := by
    intro b hb
    obtain ⟨_,_,_,near⟩ := P.sheets hb
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := Nat.card (Fiber f b))).congr
    filter_upwards [near] with c hc using Nat.card_congr hc.choose
  obtain ⟨b,hb⟩ := P.large.dense.nonempty
  exact ⟨_,fun _ hc ↦ P.large.connected.isPreconnected.constant h hc hb⟩

private theorem analytic_total {b : Cn k} (hb : cut b ≠ 0) {u : T → ℂ}
    (hu : ∀ z ∈ f ⁻¹' {b}, HolAt u z) : AnalyticAt ℂ (total f u) b := by
  classical
  let : Fintype (Fiber f b) := (P.finite b).fintype
  obtain ⟨g,hg,h0,near⟩ := P.sheets hb
  have ha (i : Fiber f b) : AnalyticAt ℂ (u ∘ g i) b := by
    have h : HolAt u (g i b) := by rw [h0]; exact hu _ i.property
    exact (h.comp (hg i)).analyticAt
  apply (Finset.analyticAt_sum (f := fun i ↦ u ∘ g i) Finset.univ (fun i _ ↦ ha i)).congr
  filter_upwards [near] with c hc
  obtain ⟨e,he⟩ := hc
  unfold total
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  simp only [Finset.sum_apply,Function.comp_apply,he]

/-- Trace of arbitrary scalar holomorphic germs near the fibre. -/
theorem extension {b : Cn k} {u : T → ℂ} (hu : ∀ z ∈ f ⁻¹' {b}, HolAt u z) :
    ∃ F : Cn k → ℂ, HolAt F b ∧ ∀ᶠ c in 𝓝 b, cut c ≠ 0 → F c = total f u c := by
  classical
  obtain ⟨d,hd⟩ := P.degree
  obtain ⟨C,hC⟩ := (P.finite b).isCompact.exists_bound_of_continuousOn
    (f := u) (fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt)
  have h := P.closed.eventually_nhds_fiber (p := fun z ↦ HolAt u z ∧ ‖u z‖ ≤ C+1) b (by
    intro z hz
    exact (hu z hz).eventually.and (((hu z hz).continuousAt.norm.tendsto.eventually
      (gt_mem_nhds ((hC z hz).trans_lt (lt_add_one _)))).mono fun _ h ↦ h.le))
  have ha : ∀ᶠ c in 𝓝 b, cut c ≠ 0 → AnalyticAt ℂ (total f u) c :=
    h.mono fun _ hc hn ↦ P.analytic_total hn fun _ hz ↦ (hc _ hz).1
  have hbound : ∀ᶠ c in 𝓝 b, cut c ≠ 0 → ‖total f u c‖ ≤ d * (C+1) := by
    filter_upwards [h] with c hc hn
    let : Fintype (Fiber f c) := (P.finite c).fintype
    rw [total, finsum_eq_sum_of_fintype, ← hd c hn, Nat.card_eq_fintype_card]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun i _ ↦ (hc i.val i.property).2)).trans_eq (by simp [mul_add]))
  obtain ⟨F,hF,e⟩ := exists_analyticAt_of_bounded_off_zero hbound (P.analytic b)
    (mem_closure_iff_frequently.mp (P.large.dense b)) ha
  exact ⟨F,holAt_iff.mpr hF,ha.mono fun _ hv hn ↦ e _ (hv hn).continuousAt⟩

private theorem entire {u : T → ℂ} (hu : ∀ z, HolAt u z) :
    ∃ F : Cn k → ℂ, Continuous F ∧ ∀ b, cut b ≠ 0 → F b = total f u b := by
  choose G hG e using fun b ↦ P.extension (b := b) (u := u) (fun z _ ↦ hu z)
  refine ⟨fun b ↦ G b b, continuous_iff_continuousAt.mpr fun b ↦ ?_,
    fun b ↦ (e b).self_of_nhds⟩
  apply (hG b).continuousAt.congr
  filter_upwards [(hG b).eventually,(e b).eventually_nhds] with c hc h'
  apply tendsto_nhds_unique_of_frequently_eq hc.continuousAt.tendsto (hG c).continuousAt.tendsto
  exact ((mem_closure_iff_frequently.mp (P.large.dense c)).and_eventually
    (h'.and (e c))).mono fun _ h ↦ (h.2.1 h.1).trans (h.2.2 h.1).symm

local notation "Poly" => MvPolynomial (Fin k) ℂ

/-- Algebraicity of the trace: choose a set-theoretic labelling over the good
locus. All labelled values are integral in the ring of *all functions* there.
No labelling is used in the analytic extension. -/
theorem polynomial {u : T → ℂ} (hu : ∀ z, HolAt u z) (p : Polynomial Poly) (hp : p.Monic)
    (he : ∀ z, p.eval₂ (MvPolynomial.eval (f z)) (u z) = 0) :
    ∃ q : Poly, ∀ b, cut b ≠ 0 → MvPolynomial.eval b q = total f u b := by
  classical
  obtain ⟨F,hF,e⟩ := P.entire hu
  obtain ⟨d,hd⟩ := P.degree
  let S := {b : Cn k | cut b ≠ 0}
  let ι : Poly →+* (S → ℂ) := RingHom.pi (fun b ↦ MvPolynomial.eval b.val)
  let := ι.toAlgebra
  let E (b : S) : Fin d ≃ Fiber f b.val :=
    letI : Finite (Fiber f b.val) := P.finite b.val
    (Finite.equivFinOfCardEq (hd _ b.property)).symm
  let v (i : Fin d) (b : S) := u (E b i).val
  have iv (i) : _root_.IsIntegral Poly (v i) := by
    refine ⟨p,hp,?_⟩
    funext b
    let ev := Pi.evalRingHom (fun _ : S ↦ ℂ) b
    change ev (p.eval₂ ι (v i)) = 0
    rw [Polynomial.hom_eval₂]
    have eq := he (E b i).val
    rw [(E b i).property] at eq
    exact eq
  have h : _root_.IsIntegral Poly (fun b : S ↦ F b.val) := by
    have eq : (fun b : S ↦ F b.val) = ∑ i, v i := by
      funext b
      rw [e _ b.property,total,← finsum_comp_equiv (E b),finsum_eq_sum_of_fintype,Finset.sum_apply]
    rw [eq]
    exact IsIntegral.sum v fun i _ ↦ iv i
  obtain ⟨r,hr,hr'⟩ := h
  let H (b : Cn k) := r.eval₂ (MvPolynomial.eval b) (F b)
  have hz : EqOn H (fun _ ↦ 0) S := by
    intro b hb
    let ev := Pi.evalRingHom (fun _ : S ↦ ℂ) (⟨b,hb⟩ : S)
    change r.eval₂ ι (fun x : S ↦ F x.val) = 0 at hr'
    have hh := congrArg ev hr'
    rw [Polynomial.hom_eval₂,map_zero] at hh
    exact hh
  have hc : Continuous H := by
    simp only [H,Polynomial.eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ ↦ (MvPolynomial.continuous_eval _).mul (hF.pow _)
  obtain ⟨q,hq⟩ := polynomial_of_integral hF hr fun x ↦ hz.closure hc continuous_const (P.large.dense x)
  exact ⟨q,fun b hb ↦ (hq b).symm.trans (e b hb)⟩

end Projection

/-- The extension has order at least `n` at the base point. -/
private def Small (f : T → Cn k) (cut : Cn k → ℂ) (b : Cn k) (n : ℕ) (u : T → ℂ) : Prop :=
  ∃ F : Cn k → ℂ, HolAt F b ∧ holGerm b F ∈ maximalIdeal (HolOs b) ^ n ∧
    ∀ᶠ c in 𝓝 b, cut c ≠ 0 → F c = total f u c

namespace Projection
variable (P : Projection f cut) {b : Cn k} {n : ℕ} {u v : T → ℂ}
include P

omit [T2Space T] in
private theorem congr (hu : Small f cut b n u) (h : ∀ z ∈ f ⁻¹' {b}, u =ᶠ[𝓝 z] v) :
    Small f cut b n v := by
  obtain ⟨F,hF,hm,he⟩ := hu
  refine ⟨F,hF,hm,?_⟩
  filter_upwards [he,P.closed.eventually_nhds_fiber (p := fun z ↦ u z = v z) b h] with c hc eq hn
  rw [hc hn]
  have e : (fun i : Fiber f c ↦ u i.val) = fun i : Fiber f c ↦ v i.val :=
    funext fun i ↦ eq _ i.property
  exact congrArg finsum e

omit [T2Space T] in
private theorem add (hu : Small f cut b n u) (hv : Small f cut b n v) :
    Small f cut b n (fun x ↦ u x + v x) := by
  obtain ⟨F,hF,hm,he⟩ := hu
  obtain ⟨G,hG,hm',he'⟩ := hv
  refine ⟨fun x ↦ F x + G x,hF.add hG,by rw [holGerm_add hF hG]; exact Ideal.add_mem _ hm hm',?_⟩
  filter_upwards [he,he'] with c hc hc' hn
  let : Fintype (Fiber f c) := (P.finite c).fintype
  simp only [hc hn,hc' hn,total,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

omit P [T2Space T] [Plots T] [TopologicalSpace T] in
private theorem zero : Small f cut b n (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ 0,regAt_const,by simp [holGerm_const],.of_forall fun c _ ↦ ?_⟩
  simp [total]

/-- The projection formula for a function supported at one point of the
special fibre, with an arbitrary number of factors from the base ideal. -/
private theorem one (z : T) (K : Set T) (hK : K ∈ 𝓝 z) (hc : IsClosed K)
    (hk : ∀ w ∈ f ⁻¹' {f z}, w ≠ z → w ∉ K) {a : HolOs z}
    (ha : a ∈ (maximalIdeal (HolOs (f z)) ^ n).map (HolOs.pull f (P.hol z)).toRingHom) :
    ∀ r : HolOs z, Small f cut (f z) n (K.indicator (a * r).rep) := by
  let φ := (HolOs.pull f (P.hol z)).toRingHom
  change a ∈ Submodule.span (HolOs z) (φ '' (↑(maximalIdeal (HolOs (f z)) ^ n) : Set _)) at ha
  have lift {a : HolOs z} {v : T → ℂ} (hv : Small f cut (f z) n v)
      (hz : HolAt v z) (he : holGerm z v = a)
      (hw : ∀ w ∈ f ⁻¹' {f z}, w ≠ z → ∀ᶠ y in 𝓝 w, v y = 0) :
      Small f cut (f z) n (K.indicator a.rep) := by
    apply P.congr hv
    intro w h
    by_cases e : w = z
    · subst w
      filter_upwards [hK,(holGerm_eq_iff hz a.holAt_rep).mp (he.trans a.holGerm_rep.symm)]
        with y hy hy' using hy'.trans (indicator_of_mem hy _).symm
    filter_upwards [hc.isOpen_compl.mem_nhds (hk w h e),hw w h e] with y hy hy'
    exact hy'.trans (indicator_of_notMem hy _).symm
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨q,hq,rfl⟩ := h
    intro r
    let w := K.indicator r.rep
    have eq : w =ᶠ[𝓝 z] r.rep := by filter_upwards [hK] with y hy using indicator_of_mem hy _
    have hw : HolAt w z := r.holAt_rep.congr eq.symm
    have hz (x) (hx : x ∈ f ⁻¹' {f z}) (hne : x ≠ z) : ∀ᶠ y in 𝓝 x, w y = 0 := by
      filter_upwards [hc.isOpen_compl.mem_nhds (hk x hx hne)] with y hy using indicator_of_notMem hy _
    obtain ⟨G,hG,e⟩ := P.extension (b := f z) (u := w) (by
      intro x hx
      by_cases h : x = z
      · rwa [h]
      exact (regAt_const (c := (0 : ℂ))).congr ((hz x hx h).mono fun _ hy ↦ hy.symm))
    have hp := q.holAt_rep.comp (P.hol z)
    refine lift (v := fun y ↦ q.rep (f y) * w y) ?_ (hp.mul hw) ?_ ?_
    · refine ⟨fun y ↦ q.rep y * G y,q.holAt_rep.mul hG,?_,?_⟩
      · rw [holGerm_mul q.holAt_rep hG,q.holGerm_rep]
        exact Ideal.mul_mem_right _ _ hq
      filter_upwards [e] with c h hn
      let : Fintype (Fiber f c) := (P.finite c).fintype
      simp only [h hn,total,finsum_eq_sum_of_fintype,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [i.property]
    · change holGerm z (fun y ↦ (q.rep ∘ f) y * w y) = _
      rw [holGerm_mul hp hw,holGerm_congr eq,r.holGerm_rep,← HolOs.pull_holGerm _ _ q.holAt_rep,
        q.holGerm_rep]
      rfl
    · intro x hx hne
      filter_upwards [hz x hx hne] with y hy using by rw [hy,mul_zero]
  | zero =>
    intro r
    exact lift zero regAt_const (by rw [holGerm_const,map_zero,zero_mul])
      (fun _ _ _ ↦ .of_forall fun _ ↦ rfl)
  | add a b _ _ ia ib =>
    intro r
    refine lift (P.add (ia r) (ib r)) ?_ ?_ ?_
    · apply ((a*r).holAt_rep.add (b*r).holAt_rep).congr
      filter_upwards [hK] with y hy using by simp [indicator_of_mem hy]
    · refine (holGerm_congr (g := fun x ↦ (a*r).rep x + (b*r).rep x) ?_).trans ?_
      · filter_upwards [hK] with y hy using by simp [indicator_of_mem hy]
      rw [holGerm_add (a*r).holAt_rep (b*r).holAt_rep,HolOs.holGerm_rep,HolOs.holGerm_rep,add_mul]
    · intro x hx hne
      filter_upwards [hc.isOpen_compl.mem_nhds (hk x hx hne)] with y hy
      simp only [indicator_of_notMem (show y ∉ K from hy),add_zero]
  | smul s a _ ia =>
    intro r
    rw [smul_eq_mul,mul_comm s a,mul_assoc]
    exact ia _

/-- The trace preserves order in the ideal of the special fibre. There is no
regularity assumption on the source or reducedness assumption on this fibre. -/
theorem order [RegularSpace T] (hu : ∀ z ∈ f ⁻¹' {b}, HolAt u z)
    (h : ∀ z ∈ f ⁻¹' {b}, holGerm z u ∈
      (maximalIdeal (HolOs (f z)) ^ n).map (HolOs.pull f (P.hol z)).toRingHom)
    {F : Cn k → ℂ} (hF : HolAt F b) (he : ∀ c, cut c ≠ 0 → F c = total f u c) :
    holGerm b F ∈ maximalIdeal (HolOs b) ^ n := by
  classical
  have step (S : Set T) (hs : S.Finite) : S ⊆ f ⁻¹' {b} →
      ∃ v, Small f cut b n v ∧ ∀ z ∈ f ⁻¹' {b}, ∀ᶠ w in 𝓝 z, v w = if z ∈ S then u w else 0 := by
    induction S, hs using Set.Finite.induction_on with
    | empty => exact fun _ ↦ ⟨_,zero,fun _ _ ↦ .of_forall fun _ ↦ by simp⟩
    | @insert z S hz _ ih =>
      intro sub
      have hz' : f z = b := sub (mem_insert _ _)
      obtain ⟨v,hv,ev⟩ := ih (subset_trans (subset_insert _ _) sub)
      have hx : z ∈ ((f ⁻¹' {b}) \ {z})ᶜ := fun h ↦ h.2 rfl
      obtain ⟨K,hK,hc,hk⟩ := exists_mem_nhds_isClosed_subset
        ((show (f ⁻¹' {b} \ {z}).Finite from (P.finite b).sdiff).isClosed.isOpen_compl.mem_nhds hx)
      have ht := P.one z K hK hc (fun w hw hn hw' ↦ hk hw' ⟨by rwa [← hz'],hn⟩) (h z hz') 1
      rw [hz',mul_one] at ht
      refine ⟨_,P.add ht hv,fun w hw ↦ ?_⟩
      by_cases e : w = z
      · subst w
        filter_upwards [ev z hw,hK,rep_holGerm (hu z hw)] with y hy hyK he'
        simp [indicator_of_mem hyK,hy,he',hz]
      have out : w ∉ K := fun hw' ↦ hk hw' ⟨hw,e⟩
      filter_upwards [ev w hw,hc.isOpen_compl.mem_nhds out] with y hy hn
      simp [indicator_of_notMem (show y ∉ K from hn),hy,e]
  obtain ⟨v,hv,ev⟩ := step _ (P.finite b) Subset.rfl
  obtain ⟨G,hG,hg,e⟩ := P.congr (v := u) hv fun z hz ↦ (ev z hz).mono fun _ h ↦ by simpa [hz] using h
  suffices hh : F =ᶠ[𝓝 b] G by rwa [holGerm_congr hh]
  filter_upwards [e.eventually_nhds,hG.eventually,hF.eventually] with c hc hc' hc''
  apply tendsto_nhds_unique_of_frequently_eq hc''.continuousAt.tendsto hc'.continuousAt.tendsto
  exact ((mem_closure_iff_frequently.mp (P.large.dense c)).and_eventually hc).mono fun _ h ↦
    (he _ h.1).trans (h.2 h.1).symm

end Projection

#print axioms Projection.extension
#print axioms Projection.polynomial
#print axioms Projection.order
end Positive.TheoremSix.SliceTrace
