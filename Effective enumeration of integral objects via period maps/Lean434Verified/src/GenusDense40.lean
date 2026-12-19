import GenusRemove40

/-! # Mixed components: a scalar test on the dense open

All growth at a crossing is measured in an equation of the selected
boundary, even when the points of approach avoid the entire boundary.
No regularity or values on an omitted component enter the test.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.MetricCocycle
open private punct_nontrivial from GenusBoundary40
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {x : Y.ratPt}
    {K : HolLine (Off D)} {T : HolLine (Off E)} {w : Off D → ℝ}
    {v : Off E → ℝ} {g : Off E → ℂ}

/-- The pointwise test uses a possibly different divisor for the radius. -/
def AtRadius (a : Equation D x) (l : Off E → ℝ) : Prop :=
  Slow (punct E x) (fun q ↦ a.radius q.val) l ∧
    ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ q in punct E x, (l q)⁻¹ ≤ B * a.radius q.val ^ (-α)

private theorem le_of_dense (hE : SNC Y.π E) (i : D ⊆ E) {s t : Off D → ℝ}
    (hs : ∀ᶠ p in punct D x, ContinuousAt s p) (ht : ∀ᶠ p in punct D x, ContinuousAt t p)
    (h : ∀ᶠ q in punct E x, s (forgetOff i q) ≤ t (forgetOff i q)) :
    ∀ᶠ p in punct D x, s p ≤ t p := by
  rw [punct,away,eventually_comap,eventually_nhdsWithin_iff] at h
  filter_upwards [hs,ht,(punct_nhds D x).eventually h.eventually_nhds] with p hp hq he
  have := punct_nontrivial hE p.val
  have hi : Tendsto (forgetOff i) (punct E p.val) (𝓝 p) :=
    tendsto_subtype_rng.mpr (punct_nhds E p.val)
  apply le_of_tendsto_of_tendsto (hp.tendsto.comp hi) (hq.tendsto.comp hi)
  filter_upwards [(punct_nhds E p.val).eventually he] with q hq' using hq' q.property q rfl

/-- Continuity is used only at points off the selected divisor. The bound on
its equation is extended there before taking the germ at a crossing. -/
theorem AtRadius.descend (hE : SNC Y.π E) (hD : IsClosed D) (i : D ⊆ E)
    {a : Equation D x} {l : Off D → ℝ} (hl : ∀ p, 0 < l p)
    (hc : ∀ᶠ p in punct D x, ContinuousAt l p) (h : AtRadius a (l ∘ forgetOff i)) :
    AtRadius a l := by
  have hr (C t : ℝ) : ∀ᶠ p in punct D x,
      ContinuousAt (fun z : Off D ↦ C * a.radius z.val ^ (-t)) p := by
    filter_upwards [(punct_val D x).eventually (a.pos hD),
      (punct_nhds D x).eventually a.holAt_evalFn.eventually] with p hp hg
    have hm : ContinuousAt (fun z : Off D ↦ a.radius z.val) p :=
      hg.continuousAt.norm.comp continuous_subtype_val.continuousAt
    exact continuousAt_const.mul (hm.rpow_const (Or.inl (ne_of_gt hp)))
  obtain ⟨hs,α,B,hα,hB,hb⟩ := h
  refine ⟨?_,α,B,hα,hB,le_of_dense hE i
    (hc.mono fun p hp ↦ hp.inv₀ (hl p).ne') (hr B α) hb⟩
  intro ε hε
  obtain ⟨C,hC,hε'⟩ := hs ε hε
  exact ⟨C,hC,le_of_dense hE i hc (hr C ε) hε'⟩

/-- A bound on the full complement with the selected radius also gives the
weaker full-radius bound. This is not the converse inequality. -/
theorem AtRadius.full (i : D ⊆ E) (hE : IsClosed E) {a : Equation D x}
    {l : Off E → ℝ} (h : AtRadius a l) (b : Equation E x) : AtRadius b l := by
  obtain ⟨K,hK,hk⟩ := a.extra_bound b i
  have hi := inv_pos.mpr hK
  have changeR (C t : ℝ) (hC : 0 < C) (ht : 0 ≤ t) :
      ∀ᶠ q in punct E x, C * a.radius q.val ^ (-t) ≤
        C * (K⁻¹) ^ (-t) * b.radius q.val ^ (-t) := by
    filter_upwards [(punct_nhds E x).eventually hk,(punct_val E x).eventually (b.pos hE)] with q hq hp
    change 0 < b.radius q.val at hp
    rw [mul_assoc,← Real.mul_rpow hi.le hp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hi hp)
      ((inv_mul_le_iff₀ hK).mpr hq) (neg_nonpos.mpr ht)) hC.le
  obtain ⟨hs,α,B,hα,hB,hb⟩ := h
  constructor
  · intro ε hε
    obtain ⟨C,hC,hc⟩ := hs ε hε
    exact ⟨_,mul_pos hC (Real.rpow_pos_of_pos hi (-ε)),
      (hc.and (changeR C ε hC hε.le)).mono fun _ hq ↦ hq.1.trans hq.2⟩
  rcases le_total 0 α with ha | ha
  · exact ⟨α,_,hα,mul_pos hB (Real.rpow_pos_of_pos hi (-α)),
      (hb.and (changeR B α hB ha)).mono fun _ hq ↦ hq.1.trans hq.2⟩
  · have hr : 0 < a.radius x + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    have hc : ContinuousAt a.radius x := a.holAt_evalFn.continuousAt.norm
    refine ⟨0,B * (a.radius x + 1) ^ (-α),zero_lt_one,mul_pos hB (Real.rpow_pos_of_pos hr _),?_⟩
    filter_upwards [hb,(punct_nhds E x).eventually (hc.tendsto.eventually_lt_const (lt_add_one _))]
      with q hq hq'
    rw [neg_zero,Real.rpow_zero,mul_one]
    exact hq.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hq'.le (neg_nonneg.mpr ha)) hB.le)

variable {s t : (HolSheaf (Off E)).Rawˣ}

/-- At a *single* centre the quotient of adapted germs is bounded. Neither
frame is required to satisfy an estimate at any other point. -/
private theorem ratio_bound (hE : SNC Y.π E) (hv : ∀ q, 0 < v q)
    (hs : ∀ᶠ q in punct E x, T.RegAt q s) (ht : ∀ᶠ q in punct E x, T.RegAt q t)
    (ha : ∀ b : Equation E x, AtRadius b (length v s))
    (hb : ∀ b : Equation E x, AtRadius b (length v t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in punct E x, length v s q ≤ C * length v t q := by
  let f := vals s.val / vals t.val
  have hr := punctOn_val E x Set.univ
  have hh : ∀ᶠ q in punctOn E x Set.univ, HolAt (fun z : OffOn E Set.univ ↦ f z.val) q := by
    filter_upwards [hr.eventually hs,hr.eventually ht] with q hq hq'
    exact (holAt_ratio hq hq').comp regAt_subtype_val
  obtain ⟨u,hu,_⟩ := existsUnique_offOn_snc hE isOpen_univ (Set.mem_univ x) hh (by
    intro b
    obtain ⟨α,B,hα,hB,hb'⟩ := (hb b).2
    obtain ⟨A,hA,ha'⟩ := (ha b).1 ((1-α)/2) (half_pos (sub_pos.mpr hα))
    refine ⟨α + (1-α)/2,B*A,by linarith,mul_pos hB hA,?_⟩
    suffices he : ∀ᶠ q in punct E x, ‖f q‖ ≤ B*A * b.radius q.val ^ (-(α + (1-α)/2)) from hr.eventually he
    filter_upwards [hb',ha',(punct_val E x).eventually (b.pos hE.isClosed)] with q hq he hp
    have htq := norm_pos_iff.mpr (vals_ne t q)
    have e : ‖f q‖ = (length v t q)⁻¹ * length v s q := by
      have hv' := hv q
      rw [show f = vals s.val / vals t.val from rfl,Pi.div_apply,norm_div,length,length]
      field_simp
    rw [e]
    have hn : 0 ≤ length v s q := mul_nonneg (norm_nonneg _) (hv q).le
    refine (mul_le_mul hq he hn ((inv_nonneg.mpr (mul_pos htq (hv q)).le).trans hq)).trans_eq ?_
    rw [mul_mul_mul_comm,← Real.rpow_add hp,neg_add])
  have he : ∀ᶠ q in punct E x, u.rep q.val = f q := by
    have h : Tendsto (fun q : Off E ↦ (⟨q,trivial⟩ : OffOn E Set.univ)) (punct E x)
        (punctOn E x Set.univ) := tendsto_comap_iff.mpr tendsto_id
    exact h.eventually hu
  refine ⟨‖u.rep x‖+1,by positivity,?_⟩
  filter_upwards [he,(punct_nhds E x).eventually
    (u.holAt_rep.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _))] with q hq hp
  change ‖u.rep q.val‖ < _ at hp
  rw [hq,show f = vals s.val / vals t.val from rfl,Pi.div_apply,norm_div] at hp
  rw [length,length,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (norm_pos_iff.mpr (vals_ne t q))).mp hp.le) (hv q).le

/-- One trial frame suffices at a crossing: the scalar comparison is then
valid in every full-boundary adapted frame, with the same pole exponent. -/
theorem AtRadius.change_frame (hE : SNC Y.π E) (i : D ⊆ E) (hv : ∀ q, 0 < v q)
    (hs : ∀ᶠ q in punct E x, T.RegAt q s) (ht : ∀ᶠ q in punct E x, T.RegAt q t)
    (ha : ∀ b : Equation E x, AtRadius b (length v s))
    {a : Equation D x} (hb : AtRadius a (length v t)) : AtRadius a (length v s) := by
  have h := hb.full i hE.isClosed
  obtain ⟨A,hA,hst⟩ := ratio_bound hE hv hs ht ha h
  obtain ⟨B,hB,hts⟩ := ratio_bound hE hv ht hs h ha
  obtain ⟨h₁,α,C,hα,hC,h₂⟩ := hb
  have pos (b : (HolSheaf (Off E)).Rawˣ) (q : Off E) : 0 < length v b q :=
    mul_pos (norm_pos_iff.mpr (vals_ne b q)) (hv q)
  refine ⟨?_,α,B*C,hα,mul_pos hB hC,?_⟩
  · intro ε hε
    obtain ⟨M,hM,hm⟩ := h₁ ε hε
    refine ⟨A*M,mul_pos hA hM,?_⟩
    filter_upwards [hst,hm] with q hq hm'
    rw [mul_assoc]; exact hq.trans (mul_le_mul_of_nonneg_left hm' hA.le)
  · filter_upwards [hts,h₂] with q hq hp
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hB.le)
    have ps := pos s q
    have pt := pos t q
    rw [← div_eq_mul_inv,le_div_iff₀ pt,mul_comm,← div_eq_mul_inv,div_le_iff₀ ps]
    exact hq

/-- A trial is a germ on the full complement, not a line on a compactification.
No coherence between centres, between equations or across omitted axes. -/
def MixedTrial (D : Set Y.X) (T : HolLine (Off E)) (v : Off E → ℝ) : Prop :=
  ∀ x : Y.ratPt, x.val.support ∈ mixedEdge D E → ∀ a : Equation D x,
    ∃ t : (HolSheaf (Off E)).Rawˣ, (∀ᶠ q in punct E x, T.RegAt q t) ∧ AtRadius a (length v t)

/-- Once the full marking exists, nothing is needed outside `mixedEdge`.
The test can be run *before* extending across omitted components. -/
theorem MixedTrial.in_frame (h : MixedTrial D T v) (hE : SNC Y.π E) (i : D ⊆ E)
    (hv : ∀ q, 0 < v q) (hd : x.val.support ∈ D) (hs : ∀ᶠ q in punct E x, T.RegAt q s)
    (ha : ∀ b : Equation E x, AtRadius b (length v s)) (a : Equation D x) :
    AtRadius a (length v s) := by
  by_cases hx : x.val.support ∈ mixedEdge D E
  · obtain ⟨t,ht,hb⟩ := h x hx a
    exact hb.change_frame hE i hv hs ht ha
  · have e := mixedEdge_germ i hd hx
    let b : Equation E x := ⟨a.a,a.regular,
      (BlockRead.boundaryIdeal_stalk_eq_of_eventuallyEq e).symm.trans a.gen⟩
    exact ha b

/-- Descend the actual compact representative. No component separation,
smooth marking, or compatible system of test frames is assumed. -/
theorem Prolongs.remove_mixed {A : Y.X.Line} (hE : SNC Y.π E) (hD : SNC Y.π D)
    (i : D ⊆ E) (hw : ∀ p, 0 < w p) (hv : ∀ q, 0 < v q) (hr : RegularWeight K w)
    (j : FramePull (forgetOff i) K T g) (e : ∀ q, w (forgetOff i q) = ‖g q‖ * v q)
    (H : Prolongs E T v A) (hm : MixedTrial D T v) : Prolongs D K w A := by
  obtain ⟨f,hf⟩ := H
  obtain ⟨k,_,hk⟩ := hf.remove_omitted hE hD i hw hv hr j e
  refine ⟨k,fun y ↦ ?_⟩
  obtain ⟨V,b,u,ho,hy,ha,hu,hb⟩ := hk y
  refine ⟨V,b,u,ho,hy,ha,hu,?_⟩
  intro z hz hd a
  have hpos (p : Off D) : 0 < length w u p := mul_pos (norm_pos_iff.mpr (vals_ne u p)) (hw p)
  have hc : ∀ᶠ p in punct D z, ContinuousAt (length w u) p := by
    filter_upwards [punct_mem D (ho.mem_nhds hz)] with p hp using hr u p (hu p hp).1
  apply AtRadius.descend hE hD.isClosed i hpos hc
  obtain ⟨s,hs⟩ := j u
  have eq : length w u ∘ forgetOff i = length v s := by
    funext q
    simp only [Function.comp_apply,length,(hs q).2,norm_mul,e]; ring
  rw [eq]
  refine hm.in_frame hE i hv hd ?_ ?_ a
  · filter_upwards [punct_mem E (ho.mem_nhds hz)] with q hq using (hs q).1 (hu _ hq).1
  · rw [← eq]; exact hb z hz (i hd)

end Positive.Active.Deng.MetricCocycle
end
