import DengExtendCocycle

/-! # Algebraization from local punctured frames of a metrized line

We only ask for pointwise frame estimates along the removed divisor. Frames
at distinct centres need not be chosen compatibly. The change of gauge on
the open part is obtained by gluing sections of the actual quotient line.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
universe u
namespace MetricCocycle
section Matching
variable {X : Type} [TopologicalSpace X] [Plots X] {I : Type u}

/-- Equality of transition values on open overlaps suffices for an analytic
isomorphism. The raw frame values themselves need not be continuous. -/
theorem match_frames (L N : HolLine X) (V : I → Set X) (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x, ∃ i, x ∈ V i) (u v : I → (HolSheaf X).Rawˣ)
    (hu : ∀ i x, x ∈ V i → L.RegAt x (u i)) (hv : ∀ i x, x ∈ V i → N.RegAt x (v i))
    (he : ∀ i j x, x ∈ V i → x ∈ V j →
      vals (u i).val x / vals (u j).val x = vals (v i).val x / vals (v j).val x) :
    ∃ w : (HolSheaf X).Rawˣ, LineBundle.principal (HolSheaf X) w * L = N ∧
      ∀ i x, x ∈ V i → vals w.val x * vals (u i).val x = vals (v i).val x := by
  choose a ha using hc
  let f (x : X) := vals (v (a x)).val x / vals (u (a x)).val x
  have hf (i : I) (x : X) (hi : x ∈ V i) : f x = vals (v i).val x / vals (u i).val x := by
    have e := (div_eq_div_iff (vals_ne _ _) (vals_ne _ _)).mp (he i (a x) x hi (ha x))
    exact (div_eq_div_iff (vals_ne _ _) (vals_ne _ _)).mpr (by rw [mul_comm]; exact e)
  obtain ⟨s,hs,eq⟩ := exists_vals (N / L) f (by
    intro x
    refine ⟨(v (a x)).val * ↑((u (a x))⁻¹),?_,?_⟩
    · rw [div_eq_mul_inv]; exact (hv _ x (ha x)).mul (hu _ x (ha x)).inv
    · filter_upwards [(ho _).eventually_mem (ha x)] with y hy
      rw [hf _ y hy,map_mul,vals_inv,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv])
  have h : IsUnit s := Pi.isUnit_iff.mpr fun x => vals_isUnit.mp (by
    rw [eq]; exact div_ne_zero (vals_ne _ _) (vals_ne _ _))
  refine ⟨h.unit,LineBundle.principal_mul_eq_iff.mpr hs,fun i x hi => ?_⟩
  change vals s x * _ = _
  rw [eq,hf i x hi,div_mul_cancel₀ _ (vals_ne _ _)]
end Matching

variable {Y : SchFT ℂ} {D : Set Y.X} {I : Type u}

def offIncl (D : Set Y.X) : C(Off D,Y.ratPt) := ⟨Subtype.val,continuous_subtype_val⟩

def restrictLine (D : Set Y.X) (N : HolLine Y.ratPt) : HolLine (Off D) :=
  (HolSheaf.map (offIncl D) (fun _ => regAt_subtype_val)).lineMap N

def restrictUnit (D : Set Y.X) (u : (HolSheaf Y.ratPt).Rawˣ) : (HolSheaf (Off D)).Rawˣ :=
  Units.map (HolSheaf.map (offIncl D) (fun _ => regAt_subtype_val)).rawMap.toMonoidHom u

theorem vals_restrict (u : (HolSheaf Y.ratPt).Rawˣ) (p : Off D) :
    vals (restrictUnit D u).val p = vals u.val p.val :=
  HolRing.Hom.value_apply (HolOs.pull (offIncl D) (show HolAt (offIncl D) p from regAt_subtype_val))
    (u.val p.val)

/-- Comparison with the original holomorphic line, not only its Cech class. -/
theorem match_open (L : HolLine (Off D)) (C : HolCocycle Y.ratPt I)
    (u : I → (HolSheaf (Off D)).Rawˣ) (hr : ∀ i p, p.val ∈ C.domain i → L.RegAt p (u i))
    (he : ∀ i j (p : Off D), p.val ∈ C.domain i → p.val ∈ C.domain j →
      C.factor i j p.val = vals (u i).val p / vals (u j).val p) :
    (restrictLine D C.line).Isomorphic L := by
  obtain ⟨w,hw,_⟩ := match_frames (restrictLine D C.line) L
    (fun i => Subtype.val ⁻¹' C.domain i) (fun i => (C.opened i).preimage continuous_subtype_val)
    (fun p => C.cover p.val) (fun i => restrictUnit D (C.frame i)) u
    (fun i p hp => (HolSheaf.map (offIncl D) (fun _ => regAt_subtype_val)).regAt_lineMap
      (x := p) (C.regular hp)) hr (by
        intro i j p hi hj
        rw [vals_restrict,vals_restrict,← he i j p hi hj,C.transition hi hj,
          mul_div_cancel_right₀ _ (vals_ne _ _)])
  exact ⟨w,hw⟩

/-- Length in a raw gauge with positive weight. No regularity of the gauge is needed. -/
def length (w : Off D → ℝ) (u : (HolSheaf (Off D)).Rawˣ) (p : Off D) : ℝ :=
  ‖vals u.val p‖ * w p

/-- The estimate is imposed only along the removed locus, at every point of
that locus in this frame's open set. We do not assume a bound on any
holomorphic transition, or that the reciprocal length has weight zero. -/
def Adapted (D : Set Y.X) (V : Set Y.ratPt) (l : Off D → ℝ) : Prop :=
  ∀ y ∈ V, y.val.support ∈ D → ∀ a : Equation D y,
    Slow (punct D y) (fun p => a.radius p.val) l ∧
    ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punct D y, (l p)⁻¹ ≤ B * a.radius p.val ^ (-α)

def Upper (D : Set Y.X) (V : Set Y.ratPt) (l : Off D → ℝ) : Prop :=
  ∀ y ∈ V, y.val.support ∈ D → ∀ a : Equation D y,
    Slow (punct D y) (fun p => a.radius p.val) l

/-- One-sided sub-polar control on the dual leaves enough room to spend a
positive exponent on the original frame. At interior points use continuity
of the quotient, not continuity of either raw unit. -/
theorem belowPole_ratio_of_upper (hD : IsClosed D) (L : HolLine (Off D))
    {w : Off D → ℝ} (hw : ∀ p, 0 < w p) {V W : Set Y.ratPt}
    {u v : (HolSheaf (Off D)).Rawˣ}
    (hu : ∀ p : Off D, p.val ∈ V → L.RegAt p u)
    (hv : ∀ p : Off D, p.val ∈ W → L.RegAt p v)
    (ha : Upper D V (length w u)) (hb : Adapted D W (length w v)) :
    ExtendCocycle.BelowPole D (V ∩ W) (vals u.val / vals v.val) := by
  intro y hy a
  let f := vals u.val / vals v.val
  by_cases hd : y.val.support ∈ D
  · obtain ⟨α,B,hα,hB,hb'⟩ := (hb y hy.2 hd a).2
    obtain ⟨A,hA,ha'⟩ := (ha y hy.1 hd a) ((1 - α)/2) (half_pos (sub_pos.mpr hα))
    refine ⟨α + (1 - α)/2,B*A,by linarith,mul_pos hB hA,?_⟩
    suffices e : ∀ᶠ p in punct D y, ‖(vals u.val / vals v.val) p‖ ≤
        B * A * a.radius p.val ^ (-(α + (1 - α)/2)) from (punctOn_val D y (V ∩ W)).eventually e
    filter_upwards [hb',ha',(punct_val _ _).eventually (a.pos hD)] with p hp hq hr
    have hvp := norm_pos_iff.mpr (vals_ne v p)
    have he : ‖(vals u.val / vals v.val) p‖ = (length w v p)⁻¹ * length w u p := by
      have hw' := hw p
      rw [Pi.div_apply,norm_div,length,length]
      field_simp
    rw [he]
    have hn : 0 ≤ length w u p := mul_nonneg (norm_nonneg _) (hw p).le
    refine (mul_le_mul hp hq hn ((inv_nonneg.mpr (mul_pos hvp (hw p)).le).trans hp)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hr, neg_add]
  · let p : Off D := ⟨y,hd⟩
    have hh : HolAt f p := holAt_ratio (hu p hy.1) (hv p hy.2)
    have ht : Tendsto (fun q : OffOn D (V ∩ W) => q.val) (punctOn D y (V ∩ W)) (𝓝 p) := by
      exact tendsto_subtype_rng.mpr ((punct_nhds D y).comp (punctOn_val D y _))
    refine ⟨0,‖f p‖+1,zero_lt_one,by positivity, ?_⟩
    filter_upwards [ht.eventually (hh.continuousAt.norm.eventually (gt_mem_nhds
      (show ‖f p‖ < ‖f p‖ + 1 by linarith)))] with q hq
    rw [neg_zero,Real.rpow_zero,mul_one]
    exact le_of_lt hq

theorem belowPole_ratio (hD : IsClosed D) (L : HolLine (Off D))
    {w : Off D → ℝ} (hw : ∀ p, 0 < w p) {V W : Set Y.ratPt}
    {u v : (HolSheaf (Off D)).Rawˣ}
    (hu : ∀ p : Off D, p.val ∈ V → L.RegAt p u)
    (hv : ∀ p : Off D, p.val ∈ W → L.RegAt p v)
    (ha : Adapted D V (length w u)) (hb : Adapted D W (length w v)) :
    ExtendCocycle.BelowPole D (V ∩ W) (vals u.val / vals v.val) := by
  exact belowPole_ratio_of_upper hD L hw hu hv (fun y hy hd a => (ha y hy hd a).1) hb

/-- A local condition along the divisor only. -/
def HasFrames (D : Set Y.X) (L : HolLine (Off D)) (w : Off D → ℝ) : Prop :=
  ∀ y : Y.ratPt, y.val.support ∈ D →
    ∃ (V : Set Y.ratPt) (u : (HolSheaf (Off D)).Rawˣ), IsOpen V ∧ y ∈ V ∧
      (∀ p : Off D, p.val ∈ V → L.RegAt p u) ∧ Adapted D V (length w u)

theorem cover_frames (hD : IsClosed D) (L : HolLine (Off D)) {w : Off D → ℝ} (h : HasFrames D L w)
    (y : Y.ratPt) :
    ∃ (V : Set Y.ratPt) (u : (HolSheaf (Off D)).Rawˣ), IsOpen V ∧ y ∈ V ∧
      (∀ p : Off D, p.val ∈ V → L.RegAt p u) ∧ Adapted D V (length w u) := by
  by_cases hy : y.val.support ∈ D
  · exact h y hy
  · let p : Off D := ⟨y,hy⟩
    obtain ⟨u,hu⟩ := L.exists_frame p
    obtain ⟨W,hW,hp,hr⟩ := mem_nhds_iff.mp hu.eventually
    obtain ⟨V,hV,hv⟩ := isOpen_induced_iff.mp hp
    have hs : Continuous (fun z : Y.ratPt => z.val.support) :=
      Scheme.pt.continuous_support.comp continuous_subtype_val
    refine ⟨V ∩ {z | z.val.support ∉ D},u,?_,⟨?_,hy⟩,?_,fun _ hz hd => (hz.2 hd).elim⟩
    · exact hV.inter (hD.isOpen_compl.preimage hs)
    · change p ∈ Subtype.val ⁻¹' V
      rwa [hv]
    · intro q hq
      apply hW
      rw [← hv]; exact hq.1

/-- Pointwise local generators of an extension with prescribed comparison
factor on the complement. The predicate specifies the growth on each open. -/
def Presents (D : Set Y.X) (L : HolLine (Off D)) (M : Y.X.Line) (f : Off D → ℂ)
    (P : Set Y.ratPt → (HolSheaf (Off D)).Rawˣ → Prop) : Prop :=
  ∀ y : Y.ratPt, ∃ (V : Set Y.ratPt) (u : (HolSheaf Y.ratPt).Rawˣ)
    (v : (HolSheaf (Off D)).Rawˣ), IsOpen V ∧ y ∈ V ∧
      (∀ z ∈ V, (Y.holLine cxPt M).RegAt z u) ∧
      (∀ p : Off D, p.val ∈ V → L.RegAt p v ∧ vals v.val p = f p * vals u.val p.val) ∧ P V v

def Prolongs (D : Set Y.X) (L : HolLine (Off D)) (w : Off D → ℝ) (M : Y.X.Line) : Prop :=
  ∃ f, Presents D L M f (fun V v => Adapted D V (length w v))

section Marking
variable {L : HolLine (Off D)} {M : Y.X.Line} {f : Off D → ℂ}
    {P : Set Y.ratPt → (HolSheaf (Off D)).Rawˣ → Prop}

theorem Presents.ne (h : Presents D L M f P) (p : Off D) : f p ≠ 0 := by
  obtain ⟨_,_,v,_,hp,_,hv,_⟩ := h p.val
  exact left_ne_zero_of_mul (by rw [← (hv p hp).2]; exact vals_ne v p)

theorem Presents.iso (h : Presents D L M f P) :
    (restrictLine D (Y.holLine cxPt M)).Isomorphic L := by
  have hne := h.ne
  choose V u v ho hx hu hv _ using h
  obtain ⟨s,hs,_⟩ := match_frames (restrictLine D (Y.holLine cxPt M)) L
    (fun i => Subtype.val ⁻¹' V i) (fun i => (ho i).preimage continuous_subtype_val)
    (fun p => ⟨p.val,hx _⟩) (fun i => restrictUnit D (u i)) v
    (fun i p hp => (HolSheaf.map (offIncl D) (fun _ => regAt_subtype_val)).regAt_lineMap
      (x := p) (hu i p.val hp)) (fun i p hp => (hv i p hp).1) (by
      intro i j p hi hj
      rw [vals_restrict, vals_restrict, (hv i p hi).2, (hv j p hj).2,
        mul_div_mul_left _ _ (hne p)])
  exact ⟨s,hs⟩

theorem Prolongs.iso {w : Off D → ℝ} (h : Prolongs D L w M) :
    (restrictLine D (Y.holLine cxPt M)).Isomorphic L := h.choose_spec.iso
end Marking

/-- Algebraic extension of the given line, with isomorphism on the full
complement, from local estimates at boundary points alone. -/
theorem prolong [Smooth Y.π] [IsProjective Y.π] (hD : SNC Y.π D)
    (L : HolLine (Off D)) {w : Off D → ℝ} (hw : ∀ p, 0 < w p) (h : HasFrames D L w) :
    ∃ M : Y.X.Line, Prolongs D L w M := by
  choose V u ho hc hr ha using cover_frames hD.isClosed L h
  let d (i j : Y.ratPt) := vals (u i).val / vals (u j).val
  obtain ⟨C,he,hc'⟩ := ExtendCocycle.lift hD V ho (fun y => ⟨y,hc y⟩) d
    (fun i j p hi hj => holAt_ratio (hr i p hi) (hr j p hj))
    (fun i j p _ _ => by
      simp only [d,Pi.div_apply]; have hi := vals_ne (u i) p; have hj := vals_ne (u j) p
      field_simp)
    (fun i j k p _ _ _ => by
      simp only [d,Pi.div_apply]; have hj := vals_ne (u j) p; have hk := vals_ne (u k) p
      field_simp)
    (fun i j => belowPole_ratio hD.isClosed L hw (hr i) (hr j) (ha i) (ha j))
  obtain ⟨M,e⟩ := AnalyticLine.algebraize Y C.line
  obtain ⟨t,ht⟩ := e.symm
  let v (i : Y.ratPt) := t * C.frame i
  have hv (i z : Y.ratPt) (hz : z ∈ V i) : (Y.holLine cxPt M).RegAt z (v i) := by
    rw [← ht]
    exact LineBundle.regAt_principal_mul.mpr (C.regular (he.symm ▸ hz : z ∈ C.domain i))
  have hq (i j : Y.ratPt) (p : Off D) (hi : p.val ∈ V i) (hj : p.val ∈ V j) :
      vals (v i).val p.val / vals (v j).val p.val = vals (u i).val p / vals (u j).val p := by
    have hi' : p.val ∈ C.domain i := by rw [he]; exact hi
    have hj' : p.val ∈ C.domain j := by rw [he]; exact hj
    simp only [v,Units.val_mul,map_mul,Pi.mul_apply]
    rw [mul_div_mul_left _ _ (vals_ne t _),C.transition hi' hj',
      mul_div_cancel_right₀ _ (vals_ne _ _),hc' i j p hi hj]; rfl
  obtain ⟨s,_,hs⟩ := match_frames (restrictLine D (Y.holLine cxPt M)) L
    (fun i => Subtype.val ⁻¹' V i) (fun i => (ho i).preimage continuous_subtype_val)
    (fun p => ⟨p.val,hc _⟩) (fun i => restrictUnit D (v i)) u
    (fun i p hp => (HolSheaf.map (offIncl D) (fun _ => regAt_subtype_val)).regAt_lineMap
      (x := p) (hv i p.val hp)) hr (by
      intro i j p hi hj; rw [vals_restrict, vals_restrict]; exact hq i j p hi hj)
  refine ⟨M,vals s.val,fun i => ⟨V i,v i,u i,ho i,hc i,hv i,?_,ha i⟩⟩
  intro p hp
  exact ⟨hr i p hp,by rw [← vals_restrict]; exact (hs i p hp).symm⟩

/-- Forget the marking and the local estimates after construction. -/
theorem algebraize [Smooth Y.π] [IsProjective Y.π] (hD : SNC Y.π D)
    (L : HolLine (Off D)) {w : Off D → ℝ} (hw : ∀ p, 0 < w p) (h : HasFrames D L w) :
    ∃ M : Y.X.Line, (restrictLine D (Y.holLine cxPt M)).Isomorphic L := by
  obtain ⟨M,hM⟩ := prolong hD L hw h
  exact ⟨M,hM.iso⟩

#print axioms belowPole_ratio_of_upper
#print axioms Presents.iso
#print axioms prolong
#print axioms belowPole_ratio
#print axioms cover_frames
#print axioms algebraize

#print axioms match_frames
#print axioms match_open
end MetricCocycle
end Positive.Active.Deng
end
