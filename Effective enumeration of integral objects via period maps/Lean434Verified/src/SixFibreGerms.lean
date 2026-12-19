import SixKltTopology
import DengCurvePeriod

/-!
# §6.1. Continuation along rational curves in a resolution

A lift here takes values in the covering of **ambient** flag germs, even when a curve
is not immersed. On a projective line the evaluated flag is constant by the horizontal
Schwarz estimate. This says nothing by itself about transverse derivatives or about
agreement of the two endpoint germs of different chains.

For a continuous family of chains we descend the endpoint lift by testing the
double locus against the diagonal. These swept pieces glue along connected
overlaps, both for relative open and for relative closed covers. This requires
more than pointwise rational chain connectedness. We obtain local representatives
directly from sections, separately from the global comparison of fundamental groups.
-/

noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.Active.CurvePeriod

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.TheoremSix.FibreGerms

local notation "Line" => projectiveLine.ratPt
local notation "s₀" => Sp.pt (RingHom.id ℂ)

private theorem line_smooth : Smooth projectiveLine.π := by
  change Smooth (prod.fst : Sp ℂ ⨯ PSpace (Fin 2) ⟶ Sp ℂ)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (PSpace.relChart _) (PSpace.iSup_relChart _)
  intro i
  rw [← PSpace.relChartIso_hom_over]
  infer_instance

/-- The actual relative projective line used by `CurvePeriod`, with its analytic topology. -/
theorem line_simplyConnected : SimplyConnectedSpace Line := by
  have := line_smooth
  refine FibreNerve.simple_of_affine_cell (p := projectiveLine.π) s₀
    (ProjectiveLine.ofAffine (Sp ℂ) 0) ?_ (ProjectiveLine.ofAffine_π ..)
  rw [DenseRange, ProjectiveLine.range_ofAffine]
  intro y
  obtain ⟨i, hi⟩ := ProjectiveLine.exists_mem_chart y
  have h : IsIrreducible (ProjectiveLine.chart (Sp ℂ) i : Set ↥(ProjectiveLine (Sp ℂ))) := by
    rw [← ProjectiveLine.range_ofAffine, ← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn
  have hz : (ProjectiveLine.mkPt i s₀ 1).support ∈ ProjectiveLine.chart (Sp ℂ) 0 := by
    by_cases he : i = 0
    · subst i; exact ProjectiveLine.support_mkPt 0 s₀ 1
    exact (ProjectiveLine.support_mkPt_iff he s₀ 1).mpr isUnit_one
  exact closure_mono inter_subset_right
    (subset_closure_inter_of_isPreirreducible_of_isOpen h.2 (ProjectiveLine.chart _ 0).isOpen
      ⟨_, ProjectiveLine.support_mkPt i s₀ 1, hz⟩ hi)

variable {K : Type} [Field K] {R : Scheme.{0}} {ρ : R ⟶ Sp K} {s : (Sp K).pt ℂ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {obs : ρ.An s → Set (Fil V)}

section Evaluation
variable {T : Type} [TopologicalSpace T] {f : T → ρ.An s} {L : T → FlagGerm M obs}

omit [FiniteDimensional ℂ V] in
private theorem on_sheet {x : T} (hc : ContinuousAt L x) (he : ∀ z, (L z).base = f z)
    {i : Patch M obs} {g : Marking M} (hx : L x ∈ sheet _ _ i g) :
    (fun z ↦ (L z).germ.value) =ᶠ[𝓝 x] i.branch g ∘ f := by
  filter_upwards [hc.eventually ((sheet_open i g i.isOpen).eventually_mem hx)] with z hz
  exact (congrArg Germ.value hz.2).trans (congrArg (i.branch g) (he z))

private theorem eval_continuous (hf : Continuous f) (hl : Continuous L)
    (he : ∀ z, (L z).base = f z) : Continuous fun z ↦ (L z).germ.value := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨i, g, hx, hg⟩ := (L x).represented
  have h : HorizontalInCharts (i.branch g) i.domain := by
    intro y hy
    obtain ⟨n, c, hm, hhor⟩ := i.horizontal y hy
    exact ⟨n, c, hm, move_horizontal (F := i.flags ∘ c.symm) g hhor⟩
  have hfx : f x ∈ i.domain := he x ▸ hx
  exact ((h.continuousOn.continuousAt (i.isOpen.mem_nhds hfx)).comp hf.continuousAt).congr
    (on_sheet hl.continuousAt he (i := i) (g := g) ⟨hx, hg⟩).symm

end Evaluation

/-- Evaluation of an ambient germ lift on a holomorphic plot is horizontal. -/
theorem horizontal_eval {f : ℂ → ρ.An s} {L : ℂ → FlagGerm M obs} {x : ℂ} (hf : HolAt f x)
    (hl : ContinuousAt L x) (he : ∀ z, (L z).base = f z) : HAt (fun z ↦ (L z).germ.value) x := by
  obtain ⟨i, g, hx, hg⟩ := (L x).represented
  obtain ⟨_, c, hc, hh⟩ := i.horizontal (f x) (he x ▸ hx)
  have ha := ((c.regAt hc).comp hf).analyticAt
  apply ((move_horizontal (F := i.flags ∘ c.symm) g hh).comp (φ := c ∘ f) (z := x) ha).congr
  filter_upwards [hf.continuousAt.eventually (c.eventually_left_inv hc),
    on_sheet hl he (i := i) (g := g) ⟨hx, hg⟩] with z hz ez
  simp only [Function.comp_apply, hz, ez, Patch.branch]

/-- Continue any prescribed ambient germ along the whole line. Constancy concerns
its flag value, not its point in the covering. The map need not be a fibre curve. -/
theorem continue_line (hl : LocalLifts M obs) (f : C(Line, ρ.An s))
    (hf : ∀ z, HolAt f z) (a : Line) (d : FlagGerm M obs) (hd : d.base = f a) :
    ∃ L : C(Line, FlagGerm M obs), L a = d ∧ (∀ z, (L z).base = f z) ∧
      ∀ z, (L z).germ.value = d.germ.value := by
  have := line_smooth
  let : LocallyPathConnectedSpace Line := smooth_lpc projectiveLine.π s₀
  let := line_simplyConnected
  obtain ⟨L, ⟨ha, hL⟩, _⟩ := hl.covering.existsUnique_continuousMap_lifts f a d hd
  have he (z) : (L z).base = f z := congrFun hL z
  let F (z) := (L z).germ.value
  obtain ⟨p, hp, dense⟩ := projectiveLine_entire
  have hor (w) : HAt (F ∘ p) w := horizontal_eval (f := f ∘ p) (L := L ∘ p)
    ((hf _).comp (hp w)) (L.continuous.continuousAt.comp (hp w).continuousAt) (fun _ ↦ he _)
  have eq : F = fun _ ↦ F (p 0) := dense.equalizer
    (eval_continuous f.continuous L.continuous he) continuous_const
    (funext fun z ↦ horizontal_entire_eq hor z 0)
  refine ⟨L, ha, he, fun z ↦ ?_⟩
  rw [← ha]
  exact (congrFun eq z).trans (congrFun eq a).symm

/-- A genuine differential statement for any *specified local branch* through the
curve point, not just the particular global representative chosen by continuation.
The derivative is along the line only; the projections are real analytic. -/
theorem branch_line_derivative (hl : LocalLifts M obs) (f : C(Line, ρ.An s))
    (hf : ∀ z, HolAt f z) (i : Patch M obs) (g : Marking M)
    {u : ℂ → Line} {z : ℂ} (hu : ContinuousAt u z) (hi : f (u z) ∈ i.domain) (k : ℤ) :
    HasFDerivAt (𝕜 := ℝ) (fun w ↦ (i.branch g (f (u w))).P k) 0 z := by
  let d : FlagGerm M obs := sectionAt _ _ i g ⟨_, hi⟩
  obtain ⟨L, ha, he, hv⟩ := continue_line hl f hf (u z) d rfl
  have mem : L (u z) ∈ sheet _ _ i g := ha.symm ▸ (show d ∈ sheet _ _ i g from ⟨hi, rfl⟩)
  apply (hasFDerivAt_const (𝕜 := ℝ) (d.germ.value.P k) z).congr_of_eventuallyEq
  filter_upwards [hu.eventually (on_sheet L.continuous.continuousAt he mem)] with w hw
  exact congrArg (fun B : Flag M ↦ B.P k) (hw.symm.trans (hv _))

section Families
variable {T : Type} [TopologicalSpace T] {o : ρ.An s} {v : T → ρ.An s}

/-- Continuous dependence of the endpoint on the parameter, *without* a continuous
choice of paths between the two moving marks. In particular one mark can be the
identity map of the projective line. Use a connected rectangle in one sheet to
propagate continuity; the parameter space itself need not be locally connected. -/
private theorem continuous_endpoint {Z E Y : Type} [TopologicalSpace Z] [TopologicalSpace E]
    [TopologicalSpace Y] [PreconnectedSpace Z] [LocallyConnectedSpace Z] {q : E → Y}
    (hq : IsCoveringMap q) (H : C(Z × T, Y)) (P : T → C(Z, E))
    (he : ∀ t z, q (P t z) = H (z, t)) (a b : C(T, Z))
    (ha : Continuous fun t ↦ P t (a t)) : Continuous fun t ↦ P t (b t) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let Good (u : C(T, Z)) := ContinuousAt (fun t ↦ P t (u t)) t₀
  have step (z : Z) : ∃ U ∈ 𝓝 z, ∀ u v : C(T, Z), u t₀ ∈ U → v t₀ ∈ U → Good u → Good v := by
    obtain ⟨e, hz, hq'⟩ := hq.isLocalHomeomorph (P t₀ z)
    have hx : H (z, t₀) ∈ e.target := by rw [← he, hq']; exact e.map_source hz
    obtain ⟨D, hd, W, hw, hsub⟩ := mem_nhds_prod_iff.mp
      ((e.open_target.preimage H.continuous).mem_nhds hx)
    obtain ⟨U, ⟨ho, hu, hc⟩, sub⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
      (inter_mem hd ((e.open_source.preimage (P t₀).continuous).mem_nhds hz))
    refine ⟨U, ho.mem_nhds hu, fun u v h₁ h₂ hgood ↦ ?_⟩
    have mem (w : Z) (h : w ∈ U) (t : T) (ht : t ∈ W) : H (w, t) ∈ e.target :=
      hsub (show (w,t) ∈ D ×ˢ W from ⟨(sub h).1, ht⟩)
    have cv := H.continuous.comp (v.continuous.prodMk continuous_id)
    apply ((e.continuousAt_symm (mem _ h₂ _ (mem_of_mem_nhds hw))).comp
      (f := fun t ↦ H (v t, t)) cv.continuousAt).congr
    filter_upwards [hw, u.continuous.continuousAt.eventually (ho.eventually_mem h₁),
      v.continuous.continuousAt.eventually (ho.eventually_mem h₂),
      (show ContinuousAt (fun t ↦ P t (u t)) t₀ from hgood).eventually
        (e.open_source.eventually_mem (show P t₀ (u t₀) ∈ e.source from (sub h₁).2))]
      with t ht ht₁ ht₂ hp
    have ct := H.continuous.comp (continuous_id.prodMk (continuous_const (y := t)))
    apply hq.eqOn_of_comp_eqOn (g₁ := fun w ↦ e.symm (H (w, t))) (g₂ := P t)
      hc.isPreconnected (e.symm.continuousOn.comp ct.continuousOn (fun _ h ↦ mem _ h _ ht))
      (P t).continuous.continuousOn _ ht₁ _ ht₂
    · intro w h
      change q (e.symm (H (w, t))) = q (P t w)
      rw [he, hq', e.right_inv (mem _ h _ ht)]
    · rw [← he, hq', e.left_inv hp]
  let fixed (z : Z) := Good (ContinuousMap.const T z)
  have loc : IsLocallyConstant fixed := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    obtain ⟨U, hu, h⟩ := step z
    have hz := mem_of_mem_nhds hu
    filter_upwards [hu] with w hw
    exact propext ⟨h (.const T w) (.const T z) hw hz, h (.const T z) (.const T w) hz hw⟩
  obtain ⟨_, hu, h⟩ := step (a t₀)
  have start : fixed (a t₀) := h a (.const T (a t₀)) (mem_of_mem_nhds hu) (mem_of_mem_nhds hu)
    ha.continuousAt
  obtain ⟨_, hv, k⟩ := step (b t₀)
  exact k (.const T (b t₀)) b (mem_of_mem_nhds hv) (mem_of_mem_nhds hv)
    ((loc.apply_eq_of_preconnectedSpace (a t₀) (b t₀)) ▸ start : fixed (b t₀))

/-- A family of finite rational chains from `o` to `v t`. Both marked points can
vary; the parameter may be singular, disconnected, or not simply connected. Only
the line variable is required to be holomorphic. The intermediate curves may even
leave the fibre. -/
inductive Chains (o : ρ.An s) : (T → ρ.An s) → Prop where
  | nil : Chains o (fun _ ↦ o)
  | snoc (H : C(Line × T, ρ.An s)) (a b : C(T, Line))
      (hol : ∀ t z, HolAt (fun w ↦ H (w, t)) z)
      (prev : Chains o (fun t ↦ H (a t, t))) : Chains o (fun t ↦ H (b t, t))

variable {E B : Type} [TopologicalSpace E] {q : E → ρ.An s} {value : E → B}

-- The same construction will also be used for the endpoint covering. For that
-- application the observable is the unique map to Unit, not a period map.
private def LineLift (q : E → ρ.An s) (value : E → B) : Prop :=
  ∀ (f : C(Line, ρ.An s)), (∀ z, HolAt f z) → ∀ (a : Line) (d : E), q d = f a →
    ∃ L : C(Line, E), L a = d ∧ (∀ z, q (L z) = f z) ∧ ∀ z, value (L z) = value d

private theorem Chains.lift_aux (h : Chains o v) (hq : IsCoveringMap q) (hl : LineLift q value)
    (t₀ : T) (d : E) (hd : q d = v t₀) :
    ∃ L : C(T, E), L t₀ = d ∧ (∀ t, q (L t) = v t) ∧ ∀ t, value (L t) = value d := by
  induction h generalizing d with
  | nil => exact ⟨ContinuousMap.const T d, rfl, fun _ ↦ hd, fun _ ↦ rfl⟩
  | snoc H a b hol _ ih =>
    let f (t : T) : C(Line, ρ.An s) :=
      ⟨fun z ↦ H (z, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨B, hb, eb, _⟩ := hl (f t₀) (hol t₀) (b t₀) d hd
    obtain ⟨A, ha, ea, va⟩ := ih (B (a t₀)) (eb _)
    choose P hp ep vp using fun t ↦ hl (f t) (hol t) (a t) (A t) (ea t)
    have := line_smooth
    let : LocallyPathConnectedSpace Line := smooth_lpc projectiveLine.π s₀
    let := line_simplyConnected
    have hc := continuous_endpoint hq H P ep a b (by simp_rw [hp]; exact A.continuous)
    have e : ⇑(P t₀) = ⇑B := hq.eq_of_comp_eq (P t₀).continuous B.continuous
      (funext fun z ↦ (ep t₀ z).trans (eb z).symm) (a t₀) ((hp _).trans ha)
    have last := (congrFun e (b t₀)).trans hb
    refine ⟨⟨_, hc⟩, last, fun t ↦ ep t _, fun t ↦ ?_⟩
    exact (vp _ _).trans ((va t).trans ((va t₀).symm.trans ((vp t₀ (b t₀)).symm.trans
      (congrArg value last))))

/-- Pin a germ at any *last* endpoint. Transport it backwards along its chain,
then forwards simultaneously on all chains, using uniqueness on each line. -/
theorem Chains.lift (h : Chains o v) (hl : LocalLifts M obs) (t₀ : T)
    (d : FlagGerm M obs) (hd : d.base = v t₀) :
    ∃ L : C(T, FlagGerm M obs), L t₀ = d ∧ (∀ t, (L t).base = v t) ∧
      ∀ t, (L t).germ.value = d.germ.value :=
  h.lift_aux hl.covering (value := fun d : FlagGerm M obs ↦ d.germ.value) (continue_line hl) t₀ d hd

variable {S : Set (ρ.An s)} {e : C(T, S)}

/-- The double locus is allowed to be disconnected: each pair of coincident
endpoints need only lie in a preconnected part meeting the diagonal. No condition
on how the two chains meet between the marks is imposed. -/
def MeetsDiagonal (e : C(T, S)) : Prop :=
  ∀ u v, e u = e v → ∃ D : Set (T × T), _root_.IsPreconnected D ∧ (u,v) ∈ D ∧
    (∀ w ∈ D, e w.1 = e w.2) ∧ ∃ t, (t,t) ∈ D

/-- In particular, connected families of chains with prescribed endpoint work. -/
theorem meetsDiagonal_of_fibres (hc : ∀ x, _root_.IsPreconnected (e ⁻¹' {x})) :
    MeetsDiagonal e := by
  intro u v huv
  refine ⟨_, (hc (e u)).image (fun w ↦ (u,w)) (continuous_const.prodMk continuous_id).continuousOn,
    ⟨v, huv.symm, rfl⟩, ?_, u, u, rfl, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (show e w = e u from hw).symm

private theorem Chains.descend_aux (h : Chains o (fun t ↦ (e t).val))
    (he : IsQuotientMap e) (hc : MeetsDiagonal e) (hq : IsCoveringMap q) (hl : LineLift q value)
    (a : S) (d : E) (hd : q d = a.val) :
    ∃ A : C(S, E), A a = d ∧ (∀ w, q (A w) = w.val) ∧ ∀ w, value (A w) = value d := by
  obtain ⟨t₀, ht₀⟩ := he.surjective a
  obtain ⟨L, h₀, hL, hv⟩ := h.lift_aux hq hl t₀ d (by rw [ht₀]; exact hd)
  have hf : Function.FactorsThrough L e := by
    intro u v huv
    obtain ⟨D, hD, hmem, eq, t, ht⟩ := hc u v huv
    exact hq.eqOn_of_comp_eqOn hD (L.continuous.comp continuous_fst).continuousOn
      (L.continuous.comp continuous_snd).continuousOn (fun w hw ↦
        (hL _).trans ((congrArg Subtype.val (eq w hw)).trans (hL _).symm)) ht rfl hmem
  let A := he.lift L hf
  have hA (t : T) : A (e t) = L t := DFunLike.congr_fun (he.lift_comp L hf) t
  refine ⟨A, by rw [← ht₀, hA, h₀], ?_, ?_⟩
  · intro w
    obtain ⟨t, rfl⟩ := he.surjective w
    rw [hA, hL]
  · intro w
    obtain ⟨t, rfl⟩ := he.surjective w
    rw [hA, hv]

/-- Descend *ambient germs* through the endpoint quotient. It is the diagonal
and uniqueness of covering lifts, not equality of the evaluated flags, that give
agreement at double points. Neither a fundamental group nor a section is input. -/
theorem Chains.section_of_quotient (h : Chains o (fun t ↦ (e t).val))
    (he : IsQuotientMap e) (hc : MeetsDiagonal e) (hl : LocalLifts M obs)
    (a : S) (d : FlagGerm M obs) (hd : d.base = a.val) :
    ∃ A : C(S, FlagGerm M obs), A a = d ∧ (∀ w, (A w).base = w.val) ∧
      ∀ w, (A w).germ.value = d.germ.value :=
  h.descend_aux he hc hl.covering (value := fun d : FlagGerm M obs ↦ d.germ.value) (continue_line hl) a d hd

/-- The same geometry splits every ambient covering, even when the source of
`e` is not simply connected. There is no hypothesis about the action of loops. -/
theorem Chains.splits (h : Chains o (fun t ↦ (e t).val))
    (he : IsQuotientMap e) (hc : MeetsDiagonal e) : SplitsCovers S := by
  intro E _ q hq a d hd
  have := line_smooth
  let : LocallyPathConnectedSpace Line := smooth_lpc projectiveLine.π s₀
  let := line_simplyConnected
  have lift : LineLift q (fun _ ↦ ()) := by
    intro f _ b z hz
    obtain ⟨L, ⟨hL, eL⟩, _⟩ := hq.existsUnique_continuousMap_lifts f b z hz
    exact ⟨L, hL, fun w ↦ congrFun eL w, fun _ ↦ rfl⟩
  obtain ⟨A, ha, ea, _⟩ := h.descend_aux he hc hq lift a d hd
  exact ⟨A, ha, ea⟩

/-- A compact family with surjective evaluation and preconnected endpoint fibres
suffices. Neither smoothness nor simple connectivity of the parameter is needed. -/
theorem Chains.section_of_compact [CompactSpace T] [T2Space S]
    (h : Chains o (fun t ↦ (e t).val)) (he : Function.Surjective e)
    (hc : ∀ x, _root_.IsPreconnected (e ⁻¹' {x})) (hl : LocalLifts M obs)
    (a : S) (d : FlagGerm M obs) (hd : d.base = a.val) :
    ∃ A : C(S, FlagGerm M obs), A a = d ∧ (∀ w, (A w).base = w.val) ∧
      ∀ w, (A w).germ.value = d.germ.value :=
  h.section_of_quotient (e.continuous.isClosedMap.isQuotientMap e.continuous he)
    (meetsDiagonal_of_fibres hc) hl a d hd

/-- Every holomorphic line is a one-link family, with the endpoint moving
through the entire line. This does not require an affine coordinate at infinity. -/
theorem Chains.line (f : C(Line, ρ.An s)) (hf : ∀ z, HolAt f z) (a : Line) :
    Chains (f a) (⇑f) :=
  .snoc ⟨fun w ↦ f w.1, f.continuous.comp continuous_fst⟩ (.const Line a) (.id Line)
    (fun _ ↦ hf) .nil

end Families

section Gluing

variable {Y : Type} [TopologicalSpace Y] {S U : Set Y}

/-- Both pieces are open, or both closed, **relative to their union**. -/
def Pasting (S U : Set Y) : Prop :=
  let j : ↥(S ∪ U : Set Y) → Y := Subtype.val
  (IsOpen (j ⁻¹' S) ∧ IsOpen (j ⁻¹' U)) ∨ (IsClosed (j ⁻¹' S) ∧ IsClosed (j ⁻¹' U))

private theorem split_ext {E : Type} [TopologicalSpace E] {q : E → Y}
    (hs : SplitsCovers S) (hq : IsCoveringMap q) {x : Y} (hx : x ∈ S) (d : E) (hd : q d = x) :
    ∃ A : Y → E, ContinuousOn A S ∧ A x = d ∧ ∀ w ∈ S, q (A w) = w := by
  classical
  obtain ⟨L, ha, hL⟩ := hs hq ⟨x, hx⟩ d hd
  let A (y : Y) := if h : y ∈ S then L ⟨y,h⟩ else d
  have eq (y : Y) (hy : y ∈ S) : A y = L ⟨y,hy⟩ := dite_eq_left hy
  refine ⟨A, continuousOn_iff_continuous_domRestrict.mpr ?_, (eq x hx).trans ha,
    fun w hw ↦ by rw [eq w hw, hL]⟩
  exact L.continuous.congr (fun w ↦ (eq w w.property).symm)

/-- Glue prescribed lifts across a connected nonempty overlap. No compatibility
of chain choices on the overlap is assumed. -/
private theorem splits_union (hs : SplitsCovers S) (hu : SplitsCovers U)
    (hc : _root_.IsConnected (S ∩ U)) (hp : Pasting S U) : SplitsCovers (S ∪ U) := by
  classical
  intro E _ q hq a d hd
  obtain ⟨x, hxs, hxu⟩ := hc.nonempty
  have both : ∃ A B : Y → E, ContinuousOn A S ∧ ContinuousOn B U ∧
      (∀ y ∈ S, q (A y) = y) ∧ (∀ y ∈ U, q (B y) = y) ∧ A x = B x ∧
      ((a.val ∈ S ∧ A a.val = d) ∨ (a.val ∈ U ∧ B a.val = d)) := by
    rcases a.property with h | h
    · obtain ⟨A, ca, ea, fa⟩ := split_ext hs hq h d hd
      obtain ⟨B, cb, eb, fb⟩ := split_ext hu hq hxu (A x) (fa x hxs)
      exact ⟨A, B, ca, cb, fa, fb, eb.symm, .inl ⟨h, ea⟩⟩
    · obtain ⟨B, cb, eb, fb⟩ := split_ext hu hq h d hd
      obtain ⟨A, ca, ea, fa⟩ := split_ext hs hq hxs (B x) (fb x hxu)
      exact ⟨A, B, ca, cb, fa, fb, ea, .inr ⟨h, eb⟩⟩
  obtain ⟨A, B, ca, cb, fa, fb, hx, hd'⟩ := both
  have eq := hq.eqOn_of_comp_eqOn hc.isPreconnected (ca.mono inter_subset_left)
    (cb.mono inter_subset_right) (fun w hw ↦ (fa w hw.1).trans (fb w hw.2).symm) ⟨hxs,hxu⟩ hx
  let F := S.piecewise A B
  have e₁ : EqOn F A S := fun y hy ↦ piecewise_eq_of_mem _ _ _ hy
  have e₂ : EqOn F B U := by
    intro y hy
    by_cases h : y ∈ S
    · exact (e₁ h).trans (eq ⟨h,hy⟩)
    exact piecewise_eq_of_notMem _ _ _ h
  let j : ↥(S ∪ U : Set Y) → Y := Subtype.val
  have c₁ : ContinuousOn (F ∘ j) (j ⁻¹' S) :=
    (ca.congr e₁).comp continuous_subtype_val.continuousOn (fun _ h ↦ h)
  have c₂ : ContinuousOn (F ∘ j) (j ⁻¹' U) :=
    (cb.congr e₂).comp continuous_subtype_val.continuousOn (fun _ h ↦ h)
  have cf : ContinuousOn (F ∘ j) ((j ⁻¹' S) ∪ (j ⁻¹' U)) := hp.elim
    (fun h ↦ c₁.union_of_isOpen c₂ h.1 h.2) (fun h ↦ c₁.union_of_isClosed c₂ h.1 h.2)
  have cu : Continuous (F ∘ j) := continuousOn_univ.mp (cf.mono fun w _ ↦ w.property)
  refine ⟨⟨_, cu⟩, ?_, fun w ↦ ?_⟩
  · exact hd'.elim (fun h ↦ (e₁ h.1).trans h.2) (fun h ↦ (e₂ h.1).trans h.2)
  · exact w.property.elim (fun h ↦ (congrArg q (e₁ h)).trans (fa _ h))
      (fun h ↦ (congrArg q (e₂ h)).trans (fb _ h))

end Gluing

/-! ## Geometry of the exceptional set -/

/-- Finite assembly of chain sweeps. A new piece may meet several earlier
ones, provided its intersection with their union is nonempty and connected.
This includes a tree of embedded projective lines. This is *more* data than the
existence of some chain joining each pair of points. -/
inductive ChainCover : Set (ρ.An s) → Prop where
  | sweep {S : Set (ρ.An s)} {T : Type} [TopologicalSpace T] {o : ρ.An s}
      (e : C(T, S)) (chains : Chains o (fun t ↦ (e t).val)) (quot : IsQuotientMap e)
      (diag : MeetsDiagonal e) (conn : _root_.IsConnected S) : ChainCover S
  | paste {S U : Set (ρ.An s)} (left : ChainCover S) (right : ChainCover U)
      (overlap : _root_.IsConnected (S ∩ U)) (top : Pasting S U) : ChainCover (S ∪ U)

namespace ChainCover
variable {S U : Set (ρ.An s)}

/-- In particular, no chain data are needed on the isomorphism locus. -/
theorem of_subsingleton (hn : S.Nonempty) (hs : S.Subsingleton) : ChainCover S := by
  obtain ⟨a, ha⟩ := hn
  refine .sweep (.id S) (o := a) ?_ (Homeomorph.refl S).isQuotientMap
    (meetsDiagonal_of_fibres fun _ ↦ isPreconnected_singleton) ⟨⟨a, ha⟩, hs.isPreconnected⟩
  have e : (fun t : S ↦ t.val) = fun _ ↦ a := funext fun t ↦ hs t.property ha
  change Chains a (fun t : S ↦ t.val)
  rw [e]
  exact .nil

/-- Parameter spaces can carry their own monodromy; we use only connectedness,
compactness and the connectedness of the fibres of the endpoint map. -/
theorem of_compact [T2Space (ρ.An s)] {T : Type} [TopologicalSpace T] [CompactSpace T]
    [ConnectedSpace T] {o : ρ.An s} (e : C(T, S)) (h : Chains o (fun t ↦ (e t).val))
    (he : Function.Surjective e) (hc : ∀ y, _root_.IsPreconnected (e ⁻¹' {y})) : ChainCover S := by
  refine .sweep e h (e.continuous.isClosedMap.isQuotientMap e.continuous he)
    (meetsDiagonal_of_fibres hc) ?_
  have eq : range (fun t ↦ (e t).val) = S := by
    refine subset_antisymm (range_subset_iff.mpr fun t ↦ (e t).property) (fun y hy ↦ ?_)
    obtain ⟨t, ht⟩ := he ⟨y,hy⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  rw [← eq]
  exact isConnected_range (continuous_subtype_val.comp e.continuous)

/-- No nonsingularity hypothesis on the image, and no immersion hypothesis on
the curve. Injectivity here is on points, not on tangent spaces. -/
theorem line [T2Space (ρ.An s)] (f : C(Line, ρ.An s)) (hf : ∀ z, HolAt f z)
    (hi : Function.Injective f) : ChainCover (range f) := by
  let := line_simplyConnected
  let e : C(Line, range f) := ⟨rangeFactorization f, f.continuous.rangeFactorization⟩
  refine of_compact e (Chains.line f hf (Classical.arbitrary Line)) rangeFactorization_surjective
    (fun y ↦ Set.Subsingleton.isPreconnected ?_)
  intro a ha b hb
  exact hi (congrArg Subtype.val (show e a = e b from (show e a = y from ha).trans
    (show e b = y from hb).symm))

/-- In particular, this applies to the actual analytification of a morphism
from the projective line to a complex scheme. -/
theorem algebraic_line {σ : R ⟶ Sp ℂ} [T2Space (σ.An s₀)]
    (f : projectiveLine.X ⟶ R) (w : f ≫ σ = projectiveLine.π)
    (hi : Function.Injective (f.an (s := s₀) w)) : ChainCover (range (f.an (s := s₀) w)) :=
  line ⟨_, f.continuous_an w⟩ (fun z ↦ f.regAt_an w z) hi

/-- For closed components the only incidence test is connected, nonempty
intersection. In particular a single common point is enough. -/
theorem union_closed (hS : ChainCover S) (hU : ChainCover U) (hs : IsClosed S)
    (hu : IsClosed U) (hc : _root_.IsConnected (S ∩ U)) : ChainCover (S ∪ U) :=
  .paste hS hU hc (.inr ⟨hs.preimage continuous_subtype_val, hu.preimage continuous_subtype_val⟩)

theorem connected (h : ChainCover S) : _root_.IsConnected S := by
  induction h with
  | sweep _ _ _ _ hc => exact hc
  | paste _ _ hc _ il ir => exact il.union hc.nonempty ir

/-- All ambient coverings split over the assembly, with arbitrary specified
point on the chosen sheet. No assumption that a piece itself is simply connected. -/
theorem splits (h : ChainCover S) : SplitsCovers S := by
  induction h with
  | sweep _ c he hd _ => exact c.splits he hd
  | paste _ _ hc hp il ir => exact splits_union il ir hc hp

/-- Even if the observation was not assumed constant on `S`, evaluation of
any continuous ambient germ section is constant there. -/
theorem value_eq (h : ChainCover S) (hl : LocalLifts M obs)
    (L : ρ.An s → FlagGerm M obs) (hc : ContinuousOn L S) (he : ∀ y ∈ S, (L y).base = y)
    {x y : ρ.An s} (hx : x ∈ S) (hy : y ∈ S) : (L x).germ.value = (L y).germ.value := by
  induction h generalizing x y with
  | @sweep S T _ o e c hq hd conn =>
    obtain ⟨A, ha, hA, hv⟩ := c.section_of_quotient hq hd hl ⟨y,hy⟩ (L y) (he y hy)
    let := isConnected_iff_connectedSpace.mp conn
    have eq : (fun t : S ↦ L t.val) = ⇑A := hl.covering.eq_of_comp_eq
      (continuousOn_iff_continuous_domRestrict.mp hc) A.continuous
      (funext fun t ↦ (he _ t.property).trans (hA t).symm) ⟨y,hy⟩ ha.symm
    exact (congrArg (fun d : FlagGerm M obs ↦ d.germ.value) (congrFun eq ⟨x,hx⟩)).trans (hv _)
  | @paste S U _ _ overlap _ il ir =>
    obtain ⟨z, hz, hz'⟩ := overlap.nonempty
    have to_z : ∀ w ∈ S ∪ U, (L w).germ.value = (L z).germ.value := by
      intro w hw
      exact Or.elim hw
        (fun h ↦ il (hc.mono subset_union_left) (fun t ht ↦ he t (.inl ht)) h hz)
        (fun h ↦ ir (hc.mono subset_union_right) (fun t ht ↦ he t (.inr ht)) h hz')
    exact (to_z _ hx).trans (to_z _ hy).symm

/-- Through every specified germ, a continuous section on the whole assembly,
with the same flag even across different pieces. -/
theorem continue_germ (h : ChainCover S) (hl : LocalLifts M obs) (a : S)
    (d : FlagGerm M obs) (hd : d.base = a.val) :
    ∃ L : C(S, FlagGerm M obs), L a = d ∧ (∀ w, (L w).base = w.val) ∧
      ∀ w, (L w).germ.value = d.germ.value := by
  obtain ⟨L, hc, ha, he⟩ := split_ext h.splits hl.covering a.property d hd
  refine ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩, ha, fun w ↦ he _ w.property,
    fun w ↦ (h.value_eq hl L hc he w.property a.property).trans ?_⟩
  rw [ha]

private theorem fixed_of_section {Y E T : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [TopologicalSpace E] {q : E → Y} (hq : IsCoveringMap q) (f : C(T,Y))
    (A : C(T,E)) (he : ∀ t, q (A t) = f t) (a : T) (d : E) (hd : q d = f a) (ha : A a = d)
    (γ : FundamentalGroup T a) : hq.monodromy (γ.toPath.map f) ⟨d,hd⟩ = ⟨d,hd⟩ := by
  have eq : f = (⟨q,hq.continuous⟩ : C(E,Y)).comp A := ContinuousMap.ext fun t ↦ (he t).symm
  subst f d
  rw [Path.Homotopic.Quotient.map_comp]
  exact hq.monodromy_map (γ.toPath.map A)

/-- Actual fixed **germ**, as opposed to equality of projected flag values.
This is local to this set; no statement here about loops outside it. -/
theorem germ_fixed (h : ChainCover S) (hl : LocalLifts M obs) (a : S)
    (d : FlagGerm M obs) (hd : d.base = a.val) (γ : FundamentalGroup S a) :
    hl.covering.monodromy (γ.toPath.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, ρ.An s)))
      ⟨d,hd⟩ = ⟨d,hd⟩ := by
  obtain ⟨L, ha, hL, _⟩ := h.continue_germ hl a d hd
  exact fixed_of_section hl.covering ⟨Subtype.val, continuous_subtype_val⟩ L hL a d hd ha γ

/-- Use only the ambient endpoint covering. The swept subset does not even
need to be locally path connected. -/
theorem vanishing [Smooth ρ] (h : ChainCover S) : VanishingLoops S := by
  let := smooth_lpc ρ s
  have sc (y : ρ.An s) : ∃ W : Set (ρ.An s), IsOpen W ∧ y ∈ W ∧ SimplyConnectedSpace W := by
    obtain ⟨c, hy⟩ := (ρ.smoothAt y.val.support).hasDim_an (x := y)
    let e := c.toOpenPartialHomeomorph
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hy))
    have hb := Metric.mem_ball_self (x := e y) hr
    have ct := (convex_ball (e y) r).contractibleSpace ⟨e y, hb⟩
    have := (e.symm.homeomorphOfImageSubsetSource sub rfl).contractibleSpace_iff.mp ct
    exact ⟨_, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball sub,
      ⟨e y, hb, e.left_inv hy⟩, inferInstance⟩
  obtain ⟨y, hy⟩ := h.connected.nonempty
  let a : S := ⟨y,hy⟩
  obtain ⟨L, _, eL⟩ := h.splits (endpoint_covering sc y) a ⟨y,.refl y⟩ rfl
  exact ⟨a, Endpoint.map_eq_one sc ⟨Subtype.val, continuous_subtype_val⟩ L L.continuous eL a⟩

end ChainCover

section Resolution

variable {X : Scheme.{0}} {π : X ⟶ Sp K} {period : π.An s → Set (Fil V)}

/-- Pointed descent directly from a single swept fibre. The analytic input on
the nearby fibres is just that used by `exists_germ_of_section`. In particular,
no smoothness of the fibre, projectivity, or global comparison is needed. -/
theorem exists_germ_of_chainCover [CharZero K] [LocallyOfFiniteType π] [T2Space (ρ.An s)]
    {p : R ⟶ X} [Surjective p] [IsProper p] (wp : p ≫ π = ρ)
    {x : π.An s} {N : Set (π.An s)} (hl : LocalLifts M (period ∘ p.an wp)) (hn : N ∈ 𝓝 x)
    (hc : ∀ b ∈ N, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (hf : ∀ u, (N ∩ period ⁻¹' {u}).Finite) (h : ChainCover (p.an wp ⁻¹' {x}))
    (a : ↥(p.an wp ⁻¹' {x})) (d : FlagGerm M (period ∘ p.an wp)) (hd : d.base = a.val) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∃ B : π.An s → Flag M,
      Descended period U B ∧ ∀ (i : Patch M (period ∘ p.an wp)) (g : Marking M),
        d ∈ sheet _ _ i g → B ∘ p.an wp =ᶠ[𝓝 a.val] i.branch g := by
  obtain ⟨A, ha, hA, _⟩ := h.continue_germ hl a d hd
  obtain ⟨U, ho, hx, hu, B, hb, eq⟩ := exists_germ_of_section wp hl hn hc hf A hA
  exact ⟨U, ho, hx, hu, B, hb, fun i g hmem ↦ eq a i g (ha.symm ▸ hmem)⟩

open KltTopology
variable [LocallyOfFiniteType π] {I : Scheme.{0}} {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Direct descent on the resolution, without passing through `VanishingLoops`
or any comparison. Finiteness is only required on a neighbourhood of each point. -/
theorem atlasLifts_of_chainCover [CharZero K] (hp : P.Resolves i π p) (hd : DenseRange i)
    (hl : LocalLifts M (period ∘ p.an hp.over))
    (hf : ∀ x, ∃ N ∈ 𝓝 x, ∀ u, (N ∩ period ⁻¹' {u}).Finite)
    (fib : ∀ x ∉ locus i π s, ChainCover (p.an hp.over ⁻¹' {x})) : AtlasLifts M period := by
  have := hp.projective
  have := IsProjective.isProper p
  have := surjective_of_resolves hp hd
  have := IsQuasiProjective.isSeparated P.π
  obtain ⟨_, _, _, sur, inj, _⟩ := analytic_resolution hp s hd
  have cover (x : π.An s) : ChainCover (p.an hp.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i π s
    · have hi := inj.mono (preimage_mono (singleton_subset_iff.mpr hx))
      exact .of_subsingleton (sur x) (fun _ hu _ hv ↦ hi hu hv (subsingleton_singleton hu hv))
    exact fib x hx
  intro x
  obtain ⟨N, hn, fin⟩ := hf x
  obtain ⟨y, hy⟩ := sur x
  obtain ⟨j, hj, _⟩ := hl.patch y univ_mem
  let d : FlagGerm M (period ∘ p.an hp.over) := sectionAt _ _ j 1 ⟨y, hj⟩
  obtain ⟨U, ho, hx, _, B, hb, _⟩ := exists_germ_of_chainCover hp.over hl hn
    (fun b _ ↦ (cover b).connected.isPreconnected) fin (cover x) ⟨y, hy⟩ d rfl
  exact ⟨U, ho, hx, B, hb⟩

/-- Geometry is supplied only at exceptional points. The resulting comparison
is a theorem, not an input. It can also be used by `TheoremSix.klt_descent`. -/
theorem comparison_of_chainCover (hp : P.Resolves i π p) (hd : DenseRange i)
    (fib : ∀ x ∉ locus i π s, ChainCover (p.an hp.over ⁻¹' {x})) :
    ExceptionalComparison i hp.over s := by
  apply (exceptionalComparison_iff_fibre_loops hp hd).mpr
  exact fun x hx ↦ ⟨(fib x hx).connected, (fib x hx).vanishing⟩

/-- Unlike `germ_fixed`, this controls the *kernel* on each component, not just
loops in a single fibre. The extra step uses proper descent of endpoint coverings
from `SixFibreStep`. There is no assumption about fundamental groups. -/
theorem componentFixed_of_chainCover (hp : P.Resolves i π p) (hd : DenseRange i)
    (hl : LocalLifts M (period ∘ p.an hp.over))
    (fib : ∀ x ∉ locus i π s, ChainCover (p.an hp.over ⁻¹' {x})) :
    ComponentFixed (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s))
      hl.covering := by
  apply componentFixed_of_comparison hp hl
  have sur := (analytic_resolution hp s hd).2.2.2.1
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := sur x
  exact ⟨y, rfl, resolution_injective_of_fibre_loops hp hd
    (fun z hz ↦ ⟨(fib z hz).connected, (fib z hz).vanishing⟩) y⟩

end Resolution

end Positive.TheoremSix.FibreGerms

#print axioms Positive.TheoremSix.FibreGerms.line_simplyConnected
#print axioms Positive.TheoremSix.FibreGerms.horizontal_eval
#print axioms Positive.TheoremSix.FibreGerms.continue_line
#print axioms Positive.TheoremSix.FibreGerms.branch_line_derivative
#print axioms Positive.TheoremSix.FibreGerms.Chains.lift
#print axioms Positive.TheoremSix.FibreGerms.meetsDiagonal_of_fibres
#print axioms Positive.TheoremSix.FibreGerms.Chains.section_of_quotient
#print axioms Positive.TheoremSix.FibreGerms.Chains.splits
#print axioms Positive.TheoremSix.FibreGerms.Chains.section_of_compact
#print axioms Positive.TheoremSix.FibreGerms.Chains.line
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.of_subsingleton
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.of_compact
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.line
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.algebraic_line
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.union_closed
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.connected
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.splits
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.value_eq
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.continue_germ
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.germ_fixed
#print axioms Positive.TheoremSix.FibreGerms.ChainCover.vanishing
#print axioms Positive.TheoremSix.FibreGerms.exists_germ_of_chainCover
#print axioms Positive.TheoremSix.FibreGerms.atlasLifts_of_chainCover
#print axioms Positive.TheoremSix.FibreGerms.comparison_of_chainCover
#print axioms Positive.TheoremSix.FibreGerms.componentFixed_of_chainCover
