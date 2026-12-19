import PureFrameGrading

/-!
# Effective Tate twists for the actual centralizer charts (§4.3)

A twist by `(-d)` adds `d` to both indices. With the Hermitian convention
of `VHS.Model` it multiplies the flat pairing by `(-1)^d`. The reference
space, transition maps and period differential kernel are unchanged.
-/
noncomputable section
open Filter Set Topology Module AlgebraicGeometry CategoryTheory Bridge434.Cech
open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Q478.Twelve Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedFrames
open Q478.Twelve.CentralPolarization Q478.Twelve.CentralVariation
open Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open Positive.TransportAdapter Positive.HodgeAdapter Positive.Active.PureFrameGrading
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.PureFrameTate
attribute [local instance] discreteGL discreteGL_spec

section Twist
variable {B : Type} [AddCommGroup B] [Module ℂ B] (d : ℤ)

/-- Tate twist `(-d)` on the graded fibre, including its degree operator. -/
def twist (D : HodgeGrading ℂ B) : HodgeGrading ℂ B where
  piece p := D.piece (p-d)
  degree := D.degree + (d : ℂ) • LinearMap.id
  homogeneous p v hv := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      D.homogeneous _ _ hv, ← add_smul, Int.cast_sub, sub_add_cancel]
  decompose v := by
    obtain ⟨s,f,hf,hs⟩ := D.decompose v
    refine ⟨s.image (· + d), fun p ↦ f (p-d), ?_, ?_⟩
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      simpa only [add_sub_cancel_right] using hf j hj
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      simpa only [add_sub_cancel_right] using hs

theorem twist_step (D : HodgeGrading ℂ B) (p : ℤ) :
    (twist d D).step p = D.step (p-d) := by
  apply le_antisymm
  · exact iSup₂_le fun i hi ↦ D.piece_le_step (sub_le_sub_right hi d)
  · refine iSup₂_le fun i hi ↦ ?_
    have h := (twist d D).piece_le_step (show p ≤ i+d by omega)
    simpa only [twist, add_sub_cancel_right] using h

def twistForm (q : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ) := (sg d : ℂ) • q

theorem twistForm_apply (q : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ) (v w : B) :
    twistForm d q v w = (sg d : ℂ) * q v w := rfl

private theorem sign (p : ℤ) : sg p * sg d = sg (p-d) := by
  have he : sg p = sg (p-d) * sg d := by
    unfold sg
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), sub_add_cancel]
  rw [he]
  rcases sg_eq d with h | h <;> simp [h]

theorem twist_polarizes {q : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ} {D : HodgeGrading ℂ B}
    (h : Polarizes q D) : Polarizes (twistForm d q) (twist d D) where
  symm := by
    constructor
    intro u v
    change conj (twistForm d q u v) = twistForm d q v u
    rw [twistForm_apply,twistForm_apply,map_mul,Complex.conj_ofReal,h.symm.eq]
  orth := by
    intro i j hij v w hv hw
    rw [twistForm_apply, h.orth (show i-d ≠ j-d by omega) hv hw, mul_zero]
  pos := by
    intro p v hv hn
    rw [twistForm_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← mul_assoc, sign]
    exact h.pos (i := p-d) hv hn

end Twist

section Analytic
variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Fil B} {x : E} (d : ℤ)

def reindex (f : E → Fil B) : E → Fil B := fun y p ↦ f y (p-d)

theorem reindex_horizontal (h : Horizontal f x) : Horizontal (reindex d f) x where
  rank p := h.rank (p-d)
  lift p v hv := by
    obtain ⟨s,hs,hv',ht⟩ := h.lift (p-d) v hv
    refine ⟨s,⟨hs.hol,hs.mem⟩,hv',fun u ↦ ?_⟩
    change _ ∈ f x (p-1-d)
    rw [show p-1-d = p-d-1 by omega]
    exact ht u

theorem reindex_invisible (f : E → Fil B) (x : E) :
    invisible (reindex d f) x = invisible f x := by
  ext u
  constructor
  · intro h p s hs
    have he : IsSection (reindex d f) x (p+d) s := by
      refine ⟨hs.hol, ?_⟩
      simpa only [reindex, add_sub_cancel_right] using hs.mem
    simpa only [reindex, add_sub_cancel_right] using h (p+d) s he
  · exact fun h p s hs ↦ h (p-d) s ⟨hs.hol,hs.mem⟩

theorem reindex_frame (h : FlagFrameAt f x) : FlagFrameAt (reindex d f) x := by
  obtain ⟨U,A,ho,hx,ha,hh,hi,hf⟩ := h
  exact ⟨U,A,ho,hx,ha,hh,hi,fun y hy ↦ ⟨(hf y hy).1,fun p ↦ (hf y hy).2 (p-d)⟩⟩

end Analytic

section Source
open PeriodDomainInput
attribute [local instance] PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
variable {W V : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {R : Data W} {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)}
  {hΓ : Γ ≤ realIsometries R.Q}

/-- Only purity of the source flags is needed on each chart. In particular no
invariance of the auxiliary finite basis used by `Data.model` is needed. -/
theorem of_pure {X I : Type} {U : I → Set X} {q : I → X → Flag (R.model b)}
    (hp : ∀ i x, x ∈ U i → R.Pure b (q i x).fil) :
    letI := R.flagAction b Γ hΓ
    PureFrameGrading.Compatible b Γ U q := by
  let := R.flagAction b Γ hΓ
  let := R.domainAction b Γ hΓ
  let D := R.datum b Γ hΓ
  refine ⟨D.realForm, D.iso, ?_, R.weight, fun i x hx ↦ R.reality b ⟨q i x, hp i x hx⟩⟩
  intro g F p v
  have he := R.mem_flagAction b Γ hΓ g F
  constructor
  · intro hv
    refine ⟨(he p v).mp hv.1, fun w hw ↦ ?_⟩
    exact (D.iso g w v).symm.trans (hv.2 _ ((he _ _).mpr hw))
  · intro hv
    refine ⟨(he p v).mpr hv.1, fun w hw ↦ ?_⟩
    obtain ⟨u,rfl⟩ := (rho b g).surjective w
    exact (D.iso g u v).trans (hv.2 _ ((he _ _).mp hw))

universe u
variable {S S₀ : Scheme.{0}} {D : Atlas S} {D₀ : Atlas S₀}
  {J : ComplexAtlas D} {J₀ : ComplexAtlas D₀} {f : J.obj ⟶ J₀.obj}
  {P : FinitePatch J} [Countable Γ] (L : R.Lifts.{u} b Γ hΓ J₀.reduced)

/-- The same representatives as in the estimate, with their model explicit. -/
abbrev actual (x : J₀.obj.ratPt) : LiftGerm (Flag (R.model b)) x :=
  J₀.liftReduced (L.toPolarizedCover (J := J₀)).selected x

/-- The germ actually used in `PolarizedCover.Estimate` remains pure on its
whole domain, including the transport back from the reduction. -/
theorem selected_pure (x y : J₀.obj.ratPt)
    (hy : y ∈ (actual L x).dom) :
    R.Pure b ((actual L x).extend y).fil := by
  let P₀ := L.toPolarizedCover (J := J₀)
  let := P₀.flagAction
  let i := (P₀.presentation.cover (J₀.objPoints.symm x)).choose
  let j := (L.cover i).choose
  rw [LiftGerm.extend_eq _ hy]
  exact (L.val j ⟨J₀.objPoints.symm y, hy⟩).property

/-- The selected normalized atlas in the enumeration hypotheses satisfies the
real and equivariance conditions of `PureFrameGrading` automatically. -/
theorem selected_compatible :
    letI := finiteDimensional_real b
    letI := R.flagAction b Γ hΓ
    ∀ F : SelectedFrame Γ W (actual L) f P,
      PureFrameGrading.Compatible b Γ F.A F.q := by
  let := finiteDimensional_real b
  let := R.flagAction b Γ hΓ
  intro F
  apply of_pure (hΓ := hΓ)
  intro i x hx
  rw [F.eq, Function.comp_apply]
  exact selected_pure L _ _ (F.sub i hx)

end Source

section Frame
variable {W V N G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup N] [Module ℝ N] [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {X A I : Type} [TopologicalSpace X] [TopologicalSpace A]
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  {s t : A → X} {e : X → A} {m : Composition s t}
  (C : FrameCover G W N U q s t e m) (H : PureFrameGrading.Compatible b G U q)

/-- The width of the original flag, uniform on the whole atlas. -/
def width (M : Model V) := M.hi - M.lo

omit [FiniteDimensional ℂ V] in
theorem width_nonneg (M : Model V) : 0 ≤ width M := sub_nonneg.mpr M.le

def effective (z : C.Z.TotalSpace) := twist (width M) (H.frameGrading C z)

def pairing (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (z : C.Z.TotalSpace) :=
  twistForm (width M) (PureFrameGrading.form b C z)

theorem polarized (z : C.Z.TotalSpace) : Polarizes (pairing C b z) (effective C H z) :=
  twist_polarizes _ (H.polarizes C z)

theorem conjugate (z : C.Z.TotalSpace) (p : ℤ) (w : ℂ ⊗[ℝ] N) :
    bar _ w ∈ (effective C H z).piece (2 * width M - p) ↔ w ∈ (effective C H z).piece p := by
  change bar _ w ∈ (H.frameGrading C z).piece (2 * width M - p - width M) ↔ _
  rw [show 2 * width M - p - width M = -(p-width M) by omega]
  exact H.bar_piece C z _ _

theorem arrow (r : A) (z : C.Z.TotalSpace) (hz : s r = C.Z.proj z) :
    effective C H (C.act r z) = effective C H z ∧ pairing C b (C.act r z) = pairing C b z := by
  obtain ⟨hD,hq⟩ := H.arrow C r z hz
  exact ⟨congrArg (twist _) hD,congrArg (twistForm _) hq⟩

omit [FiniteDimensional ℂ V] in
theorem coord_germ (i : I) (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i) :
    ∀ᶠ w in 𝓝 z, coord b C i w = coord b C i z := by
  have hs : z ∈ (C.Z.localTriv i).source := by
    rw [Bundle.Trivialization.mem_source]
    change C.Z.proj z ∈ C.Z.baseSet i
    rw [C.base]; exact hz
  have hc : ContinuousAt (fun w ↦ (C.Z.localTriv i w).2) z :=
    ((C.Z.localTriv i).continuousAt hs).snd
  have hv : ∀ᶠ w in 𝓝 z, (C.Z.localTriv i w).2 = (C.Z.localTriv i z).2 :=
    hc.eventually ((isOpen_discrete _).eventually_mem (mem_singleton _))
  filter_upwards [hv] with w hw
  unfold coord Charts.readFrame
  rw [hw]

include H in
/-- Flatness of the entire complex polarization, with the Tate sign. -/
theorem flat_pairing : IsLocallyConstant (pairing C b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  let i := C.Z.indexAt (C.Z.proj z)
  have hz : C.Z.proj z ∈ U i := by
    have h := C.Z.mem_baseSet_at (C.Z.proj z)
    rw [C.base] at h
    exact h
  have ho := C.charts.ho i
  filter_upwards [C.covering.continuous.continuousAt.eventually (ho.eventually_mem hz),
    coord_germ (b := b) C i z hz] with w hw hc
  unfold pairing
  rw [(H.in_chart C w i hw).2, (H.in_chart C z i hz).2]
  unfold formAt
  rw [hc]

omit [FiniteDimensional ℂ V] in
private theorem chart_mem (z : C.Z.TotalSpace) : C.Z.proj z ∈ U (C.Z.indexAt (C.Z.proj z)) := by
  have h := C.Z.mem_baseSet_at (C.Z.proj z)
  rw [C.base] at h
  exact h

theorem mem_step (i : I) (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i)
    (p : ℤ) (w : ℂ ⊗[ℝ] N) :
    w ∈ (effective C H z).step p ↔ ∀ k v, v ∈ (q i (C.Z.proj z)).fil k →
      (coord b C i z w).val v ∈ (q i (C.Z.proj z)).fil (k + (p - width M)) := by
  rw [effective, twist_step, H.mem_step C i z hz]

/-- Both Hodge indices are nonnegative. The bound is independent of the
stabilizer, the connected component and the chosen frame. -/
theorem step_bounds (z : C.Z.TotalSpace) :
    (effective C H z).step 0 = ⊤ ∧ (effective C H z).step (2 * width M + 1) = ⊥ := by
  let i := C.Z.indexAt (C.Z.proj z)
  have hi : C.Z.proj z ∈ U i := chart_mem C z
  let F := q i (C.Z.proj z)
  constructor
  · apply top_unique
    intro w _
    rw [mem_step C H i z hi]
    intro k v hv
    by_cases hk : k ≤ M.hi
    · exact F.pos.anti (show k + (0 - width M) ≤ M.lo by unfold width; omega)
        (by rw [F.pos.top]; trivial)
    · have h := F.pos.anti (show M.hi + 1 ≤ k by omega) hv
      rw [F.pos.bot, Submodule.mem_bot] at h
      rw [h,map_zero]; exact zero_mem _
  · apply bot_unique
    intro w hw
    rw [mem_step C H i z hi] at hw
    change w = 0
    apply (coord b C i z).injective
    rw [map_zero]
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have h := hw M.lo v (by change v ∈ F.fil _; rw [F.pos.top]; trivial)
    rw [show M.lo + (2 * width M + 1 - width M) = M.hi + 1 by unfold width; omega] at h
    exact (show (coord b C i z w).val v ∈ (⊥ : Submodule ℂ V) by rw [← F.pos.bot]; exact h)

theorem nonnegative (z : C.Z.TotalSpace) {p : ℤ} (hp : (effective C H z).piece p ≠ ⊥) :
    0 ≤ p ∧ 0 ≤ 2 * width M - p := by
  obtain ⟨ht,hb⟩ := step_bounds C H z
  constructor
  · by_contra! hn
    apply hp
    apply bot_unique
    intro w hw
    have h := (effective C H z).proj_below hn (x := w) (by rw [ht]; trivial)
    rw [HodgeGrading.proj_piece _ _ _ w hw, ite_eq_left rfl] at h
    exact h
  · by_contra! hn
    exact hp (bot_unique (((effective C H z).piece_le_step
      (show 2 * width M + 1 ≤ p by omega)).trans hb.le))

/-- The deck transformation acts by the complexification of the same real
change of frame before and after twisting. -/
theorem deck (d : N ≃ₗ[ℝ] N) (z : C.Z.TotalSpace) :
    let a := LinearEquiv.baseChange ℝ ℂ N N d
    (∀ p w, a w ∈ (effective C H (retDeck C.Z d z)).step p ↔
      w ∈ (effective C H z).step p) ∧
    (∀ v w, pairing C b (retDeck C.Z d z) (a v) (a w) = pairing C b z v w) := by
  let i := C.Z.indexAt (C.Z.proj z)
  have hi : C.Z.proj z ∈ U i := chart_mem C z
  have hj : C.Z.proj (retDeck C.Z d z) ∈ U i := by rw [C.deck.proj]; exact hi
  dsimp only
  constructor
  · intro p w
    rw [mem_step C H i _ hj,mem_step C H i z hi,coord_deck,C.deck.proj]
  · intro v w
    unfold pairing
    rw [twistForm_apply,twistForm_apply,(H.in_chart C _ i hj).2,(H.in_chart C z i hi).2]
    change (sg (width M) : ℂ) * pair M (coord b C i _ _).val (coord b C i _ _).val = _
    rw [coord_deck, coord_deck]
    rfl

include H in
/-- Flatness along paths and invariance along arrows give global invariance
under every route in the normalized groupoid. -/
theorem route {z w : C.Z.TotalSpace} (h : Route C.Z.proj s C.act z w) :
    pairing C b z = pairing C b w := by
  induction h with
  | path h =>
    obtain ⟨γ⟩ := h
    have hc := (flat_pairing C H).comp_continuous γ.continuous
    simpa using hc.apply_eq_of_preconnectedSpace (0 : unitInterval) 1
  | arrow r z hz => exact (arrow C H r z hz.symm).2.symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

include H in
/-- The actual based route group acts isometrically on the twisted fibre. -/
theorem loop_isometry (z : C.Z.TotalSpace) (d : C.loopGroup z)
    (v w : ℂ ⊗[ℝ] N) :
    pairing C b z (LinearEquiv.baseChange ℝ ℂ N N d.val v)
      (LinearEquiv.baseChange ℝ ℂ N N d.val w) = pairing C b z v w := by
  have hp : pairing C b z = pairing C b (retDeck C.Z d.val z) :=
    route C H d.property
  have hd := (deck C H d.val z).2 v w
  rw [← hp] at hd
  exact hd

end Frame

section LocalModel
variable {V B E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V}
    {T : Set (End ℂ V)} (a : B ≃ₗ[ℂ] commutant T)
    (P : Flag M) (hP : ∀ g ∈ T, ∀ p v, v ∈ (grading P).piece p → g v ∈ (grading P).piece p)

/-- One fixed positive model for the entire chart. The marking here is local. -/
def localModel : Model B where
  h := twistForm (width M) (centralForm M a)
  symm := (twist_polarizes (width M) (central_polarizes P a hP)).symm
  nondeg := (twist_polarizes (width M) (central_polarizes P a hP)).nondeg
  Λ := Set.range (finBasis ℂ B)
  spans := (finBasis ℂ B).span_eq
  closed := (Set.finite_range _).isClosed
  discrete := (Set.finite_range _).isDiscrete
  lo := 0
  hi := 2 * width M
  le := mul_nonneg (by decide) (width_nonneg M)

def localFil (Y : Flag M) : Fil B := fun p ↦ centralFil a Y.fil (p - width M)

theorem local_positive (Y : Flag M)
    (hY : ∀ g ∈ T, ∀ p v, v ∈ (grading Y).piece p → g v ∈ (grading Y).piece p) :
    (localModel a P hP).Positive (localFil a Y) := by
  have hc := central_positive a P hP Y hY
  refine ⟨fun i j hij ↦ hc.anti (sub_le_sub_right hij (width M)), ?_, ?_, ?_⟩
  · change centralFil a Y.fil (0 - width M) = ⊤
    rw [show 0 - width M = M.lo - M.hi by unfold width; omega]
    exact hc.top
  · change centralFil a Y.fil (2 * width M + 1 - width M) = ⊥
    rw [show 2 * width M + 1 - width M = M.hi - M.lo + 1 by unfold width; omega]
    exact hc.bot
  · intro p v hv hn hz
    have h := twist_polarizes (width M) (central_polarizes Y a hY)
    refine h.pos (i := p) ?_ hn
    rw [← h.grade_eq, twist_step, twist_step, pull_step, pull_step, centralGrading_step,
      centralGrading_step, grading_step, ← Submodule.comap_comp, ← Submodule.comap_comp]
    exact ⟨hv,hz⟩

/-- Stabilizing the Hodge pieces suffices. The operators need not fix any
auxiliary marking chosen to present the original period domain. -/
theorem local_variation {F : E → Flag M} {x : E}
    (hF : ∀ y, ∀ g ∈ T, ∀ p v, v ∈ (grading (F y)).piece p → g v ∈ (grading (F y)).piece p)
    (hh : Horizontal (fun y ↦ (F y).fil) x) :
    let c := fun y ↦ localFil a (F y)
    FlagFrameAt c x ∧ Horizontal c x ∧ HorizontalAt c x ∧
      invisible c x = invisible (fun y ↦ (F y).fil) x := by
  let f := fun y ↦ centralFil a (F y).fil
  have h := reindex_horizontal (width M) (central_horizontal a hF hh)
  refine ⟨reindex_frame (width M) (f := f) ?_, h, ?_,
    (reindex_invisible (width M) f x).trans (central_invisible a hF hh)⟩
  · apply flagFrame_of_steps (PeriodHodge.pullGrading a ((grading (F x)).centralGrading (hF x)))
    · funext r
      rw [pull_step, central_step a hF]
    · refine Eventually.of_forall fun y i j hij v hv p w hw ↦ ?_
      exact (F y).pos.anti (add_le_add_right hij p) (hv p w hw)
    · intro i
      obtain ⟨A,ha,hp⟩ := central_projections a hF hh i
      exact frame_of_projection ha hp
  · let Z : E → Flag (localModel a (F x) (hF x)) := fun y ↦
      ⟨localFil a (F y), local_positive a (F x) (hF x) (F y) (hF y)⟩
    exact all_sections (F := Z) h

end LocalModel

section Charts
variable {W V N G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup N] [Module ℝ N] [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {X A I : Type}
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  (H : PureFrameGrading.Compatible b G U q) (i : I) (o : U i)

/-- Use a normed space of continuous operators to express the analytic assertions.
No norm on the tensor product of the real reference space is required. -/
abbrev chartEquiv (G : Type) [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [MulAction G (Flag M)] (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (U : I → Set X)
    (q : I → X → Flag M) (i : I) := toCommutant (stabilizerOps G b ((U i).domRestrict (q i)))

abbrev chartSpace (G : Type) [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [MulAction G (Flag M)] (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (U : I → Set X)
    (q : I → X → Flag M) (i : I) := ↥(normedCommutant (stabilizerOps G b ((U i).domRestrict (q i))))

def modelAt : Model (chartSpace G b U q i) :=
  localModel (chartEquiv G b U q i) (q i o) (H.preserves i _ o.property)

private def inside {A : Set X} (o : A) (x : X) : A := by
  classical
  exact if hx : x ∈ A then ⟨x,hx⟩ else o

private theorem inside_eq {A : Set X} (o : A) {x : X} (hx : x ∈ A) :
    (inside o x).val = x := by simp [inside,hx]

/-- A total representative. Only the values on `U i` enter the local VHS. -/
def flagsAt (x : X) : Flag (modelAt H i o) :=
  ⟨localFil (chartEquiv G b U q i) (q i (inside o x)),
    local_positive _ _ (H.preserves i _ o.property) _ (H.preserves i _ (inside o x).property)⟩

theorem flagsAt_fil {x : X} (hx : x ∈ U i) :
    (flagsAt H i o x).fil = localFil (chartEquiv G b U q i) (q i x) := by
  change localFil _ (q i (inside o x)) = _
  rw [inside_eq o hx]

variable [TopologicalSpace X] [TopologicalSpace A]
  {s t : A → X} {e : X → A} {m : Composition s t}
  (C : FrameCover G W N U q s t e m)

/-- The parallel sheet through a frame, on the whole trivializing chart. -/
def sheet (z : C.Z.TotalSpace) (x : X) : C.Z.TotalSpace :=
  (C.Z.localTriv i).toOpenPartialHomeomorph.symm (x,(C.Z.localTriv i z).2)

omit [FiniteDimensional ℂ V] in
theorem sheet_self (z : C.Z.TotalSpace) (hz : C.Z.proj z ∈ U i) :
    sheet i C z (C.Z.proj z) = z := by
  apply (C.Z.localTriv i).symm_apply_mk_proj
  rw [Bundle.Trivialization.mem_source]
  change C.Z.proj z ∈ C.Z.baseSet i
  rwa [C.base]

omit [FiniteDimensional ℂ V] in
theorem sheet_spec (z : C.Z.TotalSpace) {x : X} (hx : x ∈ U i) :
    ContinuousAt (sheet i C z) x ∧ C.Z.proj (sheet i C z x) = x ∧
      coord b C i (sheet i C z x) = coord b C i z := by
  have hi : x ∈ (C.Z.localTriv i).baseSet := by
    change x ∈ C.Z.baseSet i
    rwa [C.base]
  refine ⟨(C.Z.localTriv i).continuousAt_symm_prodMk_left hi,
    (C.Z.localTriv i).proj_symm_apply' hi, ?_⟩
  unfold coord Charts.readFrame sheet
  rw [(C.Z.localTriv i).apply_symm_apply' hi]

def identify (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (z : C.Z.TotalSpace) :
    chartSpace G b U q i ≃ₗ[ℂ] (ℂ ⊗[ℝ] N) :=
  (chartEquiv G b U q i).trans (coord b C i z).symm

/-- The analytic model reads the actual filtration and polarization in one
fixed linear coordinate system on a parallel sheet, simultaneously at all points. -/
theorem on_sheet (z : C.Z.TotalSpace) {x : X} (hx : x ∈ U i) :
    let a := identify i C b z
    let y := sheet i C z x
    (∀ p, (flagsAt H i o x).fil p = ((effective C H y).step p).comap a.toLinearMap) ∧
    (∀ v w, (modelAt H i o).h v w = pairing C b y (a v) (a w)) := by
  obtain ⟨_,hp,hc⟩ := sheet_spec (b := b) i C z hx
  have hy : C.Z.proj (sheet i C z x) ∈ U i := hp.symm ▸ hx
  dsimp only
  constructor
  · intro p
    rw [flagsAt_fil H i o hx]
    ext v
    rw [Submodule.mem_comap, mem_step C H i _ hy, hp, hc]
    simp only [identify, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  · intro v w
    unfold pairing
    rw [(H.in_chart C _ i hy).2]
    unfold formAt
    rw [hc]
    change twistForm _ (centralForm _ _) v w = _
    rw [twistForm_apply,twistForm_apply]
    change _ = (sg (width M) : ℂ) * pair M (coord b C i z _).val (coord b C i z _).val
    simp only [identify, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl

/-- The Hodge summands themselves agree in those coordinates. -/
theorem grades_on_sheet (z : C.Z.TotalSpace) {x : X} (hx : x ∈ U i) (p : ℤ)
    (v : chartSpace G b U q i) :
    v ∈ (flagsAt H i o x).grade p ↔
      identify i C b z v ∈ (effective C H (sheet i C z x)).piece p := by
  obtain ⟨hs,hq⟩ := on_sheet H i o C z hx
  let : FiniteDimensional ℂ (ℂ ⊗[ℝ] N) := (identify i C b z).finiteDimensional
  rw [← (polarized C H (sheet i C z x)).grade_eq]
  change (v ∈ (flagsAt H i o x).fil p ∧ ∀ w, w ∈ (flagsAt H i o x).fil (p+1) →
    (modelAt H i o).h w v = 0) ↔ _
  rw [hs,hs]
  constructor
  · rintro ⟨hv,ho⟩
    refine ⟨hv,?_⟩
    intro w hw
    obtain ⟨w,rfl⟩ := (identify i C b z).surjective w
    rw [← hq]
    exact ho w hw
  · rintro ⟨hv,ho⟩
    refine ⟨hv, fun w hw ↦ ?_⟩
    rw [hq]
    exact ho _ hw

end Charts

section Smooth
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {M : Model V} {D : Model B} {n : ℕ}

/-- The analytic and immersion tests in a smooth coordinate domain, compared
with the original lifted flag. The orbit in `lifts` is only the local marking. -/
structure VariationOn (S : Set (Cn n)) (F : Cn n → Flag M) (Y : Cn n → Flag D) : Prop where
  lo : D.lo = 0
  hi : D.hi = 2 * width M
  opened : IsOpen S
  hol : ∀ x ∈ S, HolAt Y x
  lifts : ∀ x ∈ S, D.Lifts (fun y ↦ D.orbit (Y y).fil) (fun y ↦ (Y y).fil) x
  frame : ∀ x ∈ S, FlagFrameAt (fun y ↦ (Y y).fil) x
  griffiths : ∀ x ∈ S, HorizontalAt (fun y ↦ (Y y).fil) x
  kernel : ∀ x ∈ S, invisible (fun y ↦ (Y y).fil) x = invisible (fun y ↦ (F y).fil) x
  immersion : let T := {x | x ∈ S ∧ invisible (fun y ↦ (Y y).fil) x = ⊥};
               IsOpen T ∧ S ⊆ closure T

omit [FiniteDimensional ℂ V] in
/-- In particular there is an immersive point on every nonempty open part. -/
theorem VariationOn.exists_immersive {S : Set (Cn n)} {F : Cn n → Flag M}
    {Y : Cn n → Flag D} (h : VariationOn S F Y)
    {O : Set (Cn n)} (ho : IsOpen O) (hne : (S ∩ O).Nonempty) :
    ∃ x ∈ S ∩ O, invisible (fun y ↦ (Y y).fil) x = ⊥ := by
  obtain ⟨x,hx,hxo⟩ := hne
  obtain ⟨y,hy,hys,he⟩ := mem_closure_iff.mp (h.immersion.2 hx) O ho hxo
  exact ⟨y,⟨hys,hy⟩,he⟩

variable {W G : Type} [AddCommGroup W] [Module ℝ W]
  [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {X I : Type} [TopologicalSpace X] [Plots X]
  [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  (H : PureFrameGrading.Compatible b G U q) (i : I) (o : U i)

/-- The effective chart is a positive horizontal holomorphic variation with
the same immersion locus as the source. We use the stabilizer of `U i`, even
when the coordinate domain is strictly smaller than `U i`. -/
theorem chart_variation (ho : IsOpen (U i)) (hh : ChartHorizontal (U i) (q i))
    (hi : ChartImmersion (U i) (q i)) (c : Chart X (Cn n)) :
    VariationOn (c.target ∩ c.symm ⁻¹' U i) (q i ∘ c.symm) (flagsAt H i o ∘ c.symm) := by
  let S := c.target ∩ c.symm ⁻¹' U i
  let F := fun y ↦ q i (inside o (c.symm y))
  let Y := flagsAt H i o ∘ c.symm
  let f := fun y ↦ (Y y).fil
  let g := fun y ↦ (q i (c.symm y)).fil
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (c.open_target.mem_nhds hx.1)
      ((c.symm_regAt hx.1).continuousAt.preimage_mem_nhds (ho.mem_nhds hx.2))
  have hv (x : Cn n) (hx : x ∈ S) : FlagFrameAt f x ∧ Horizontal f x ∧
      HorizontalAt f x ∧ invisible f x = invisible g x := by
    have he : g =ᶠ[𝓝 x] (fun y ↦ (F y).fil) := by
      filter_upwards [hs.eventually_mem hx] with y hy
      unfold F g
      rw [inside_eq o (show c.symm y ∈ U i from hy.2)]
    have h := local_variation (chartEquiv G b U q i) (F := F)
      (fun y ↦ H.preserves i _ (inside o (c.symm y)).property) ((hh c x hx.1 hx.2).congr he)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (invisible_congr he).symm⟩
  refine ⟨rfl,rfl,hs,?_,?_,fun x hx ↦ (hv x hx).1,fun x hx ↦ (hv x hx).2.2.1,
    fun x hx ↦ (hv x hx).2.2.2,?_⟩
  · intro x hx
    exact flag_horizontal_hol (F := Y) ((hs.eventually_mem hx).mono fun y hy ↦ (hv y hy).2.1)
  · intro x hx
    filter_upwards [hs.eventually_mem hx] with y hy
    exact ⟨(Y y).pos,(hv y hy).2.1,rfl⟩
  · have he : {x | x ∈ S ∧ invisible f x = ⊥} = {x | x ∈ S ∧ invisible g x = ⊥} := by
      ext x
      exact and_congr_right fun hx ↦ by rw [(hv x hx).2.2.2]
    change IsOpen {x | x ∈ S ∧ invisible f x = ⊥} ∧ S ⊆ closure {x | x ∈ S ∧ invisible f x = ⊥}
    rw [he]
    exact hi c

end Smooth

section Selected
open PeriodDomainInput
universe u
variable {W V : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {R : Data W} {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)}
  {hΓ : Γ ≤ realIsometries R.Q} {S S₀ : Scheme.{0}} {D : Atlas S} {D₀ : Atlas S₀}
  {J : ComplexAtlas D} {J₀ : ComplexAtlas D₀} {f : J.obj ⟶ J₀.obj}
  {P : FinitePatch J} [Countable Γ] (L : R.Lifts.{u} b Γ hΓ J₀.reduced)

/-- Entry from the actual period-domain lifts. Both open dense immersion and
all the analytic hypotheses on the effective flags follow from the selected
atlas. There is no choice of a new system of lifts after normalization. -/
theorem selected_variation :
    letI := finiteDimensional_real b
    letI := R.flagAction b Γ hΓ
    ∀ (F : SelectedFrame Γ W (actual L) f P) (i : J.obj.ratPt) {n : ℕ}
      (c : Chart J.obj.ratPt (Cn n)),
      VariationOn (c.target ∩ c.symm ⁻¹' F.A i) (F.q i ∘ c.symm)
        (flagsAt (selected_compatible L F) i ⟨i,F.mem i⟩ ∘ c.symm) := by
  let := finiteDimensional_real b
  let := R.flagAction b Γ hΓ
  intro F i n c
  exact chart_variation (selected_compatible L F) i ⟨i,F.mem i⟩ (F.opened i)
    (F.horizontal i) (F.immersion i) c

end Selected

section Transitions
variable {W V N G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup N] [Module ℝ N] [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {X A I : Type} [TopologicalSpace X] [TopologicalSpace A]
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  {s t : A → X} {e : X → A} {m : Composition s t}
  (C : FrameCover G W N U q s t e m) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)

/-- Compute a change of analytic coordinates in a frame above the source. -/
private def readChange (i j : I) (r : A) (z : C.Z.TotalSpace) :=
  (identify i C b z).trans (identify j C b (C.act r z)).symm

/-- The complex transition on the intrinsic normed chart spaces. -/
def transition (i j : I) (r : A) : chartSpace G b U q i ≃ₗ[ℂ] chartSpace G b U q j :=
  readChange C b i j r (C.surj (s r)).choose

private theorem readChange_op (i j : I) (r : A) (hi : s r ∈ U i) (hj : t r ∈ U j)
    (z : C.Z.TotalSpace) (hz : s r = C.Z.proj z) {g : G}
    (hg : ∀ᶠ y in 𝓝 r, g • q i (s y) = q j (t y)) (v : chartSpace G b U q i) :
    (chartEquiv G b U q j (readChange C b i j r z v)).val =
      (rho b g).conj (chartEquiv G b U q i v).val := by
  have he := coord_change b C i j r hi hj z hz hg (identify i C b z v)
  simp only [readChange, identify, LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm] at he ⊢
  exact he

theorem transition_op (i j : I) (r : A) (hi : s r ∈ U i) (hj : t r ∈ U j) {g : G}
    (hg : ∀ᶠ y in 𝓝 r, g • q i (s y) = q j (t y)) (v : chartSpace G b U q i) :
    (chartEquiv G b U q j (transition C b i j r v)).val =
      (rho b g).conj (chartEquiv G b U q i v).val :=
  readChange_op C b i j r hi hj _ (C.surj (s r)).choose_spec.symm hg v

/-- Any frame over the source computes the very same transition. -/
theorem transition_at (i j : I) (r : A) (hi : s r ∈ U i) (hj : t r ∈ U j)
    (z : C.Z.TotalSpace) (hz : s r = C.Z.proj z) :
    transition C b i j r = (identify i C b z).trans (identify j C b (C.act r z)).symm := by
  obtain ⟨g,hg⟩ := C.charts.change i j r hi hj
  apply LinearEquiv.ext
  intro v
  apply (chartEquiv G b U q j).injective
  apply Subtype.ext
  exact (transition_op C b i j r hi hj hg v).trans (readChange_op C b i j r hi hj z hz hg v).symm

/-- Constancy is on the arrow germ, with no topology on the set of isometries. -/
theorem transition_germ (i j : I) (r : A) (hi : s r ∈ U i) (hj : t r ∈ U j) :
    ∀ᶠ a in 𝓝 r, transition C b i j a = transition C b i j r := by
  obtain ⟨g,hg⟩ := C.charts.change i j r hi hj
  filter_upwards [C.charts.hs.continuousAt.eventually ((C.charts.ho i).eventually_mem hi),
    C.charts.ht.continuousAt.eventually ((C.charts.ho j).eventually_mem hj),
    hg.eventually_nhds] with a ha hb hc
  apply LinearEquiv.ext
  intro v
  apply (chartEquiv G b U q j).injective
  apply Subtype.ext
  exact (transition_op C b i j a ha hb hc v).trans (transition_op C b i j r hi hj hg v).symm

theorem transition_comp (i j k : I) (p : Pairs s t) (hi : s p.val.1 ∈ U i)
    (hj : t p.val.1 ∈ U j) (hk : t p.val.2 ∈ U k) :
    (transition C b i j p.val.1).trans (transition C b j k p.val.2) =
      transition C b i k (m.mul p) := by
  obtain ⟨z,hz⟩ := C.surj (s p.val.1)
  have ht := C.laws.target p.val.1 z hz.symm
  rw [transition_at C b i j _ hi hj z hz.symm,
    transition_at C b j k _ (p.property ▸ hj) hk _ (p.property.symm.trans ht.symm),
    transition_at C b i k _ (by rwa [m.src]) (by rwa [m.tgt]) z ((m.src p).trans hz.symm)]
  unfold FrameCover.act
  rw [C.laws.comp p z hz.symm]
  apply LinearEquiv.ext
  intro v
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem transition_unit (i : I) (x : X) (hx : x ∈ U i) :
    transition C b i i (e x) = LinearEquiv.refl ℂ _ := by
  obtain ⟨z,rfl⟩ := C.surj x
  rw [transition_at C b i i _ (by rwa [C.es]) (by rwa [C.et]) z (C.es _)]
  unfold FrameCover.act
  rw [C.laws.unit]
  ext v
  simp

variable {b} (H : PureFrameGrading.Compatible b G U q)

/-- Read each part of a positive flag in a frame over its base point. -/
theorem at_frame (i : I) (o : U i) (x : X) (hx : x ∈ U i)
    (z : C.Z.TotalSpace) (hz : C.Z.proj z = x) :
    let a := identify i C b z
    (∀ p v, v ∈ (flagsAt H i o x).fil p ↔ a v ∈ (effective C H z).step p) ∧
    (∀ p v, v ∈ (flagsAt H i o x).grade p ↔ a v ∈ (effective C H z).piece p) ∧
    (∀ v w, (modelAt H i o).h v w = pairing C b z (a v) (a w)) := by
  subst x
  have hf := on_sheet H i o C z hx
  have hg := grades_on_sheet H i o C z hx
  dsimp only at hf ⊢
  rw [sheet_self i C z hx] at hf hg
  exact ⟨fun p v ↦ by rw [hf.1]; rfl,hg,hf.2⟩

/-- Preservation of the full polarized Hodge flag in the analytic models. -/
theorem transition_preserves (i j : I) (u : U i) (v : U j) (r : A)
    (hi : s r ∈ U i) (hj : t r ∈ U j) :
    let a := transition C b i j r
    (∀ p w, a w ∈ (flagsAt H j v (t r)).fil p ↔ w ∈ (flagsAt H i u (s r)).fil p) ∧
    (∀ p w, a w ∈ (flagsAt H j v (t r)).grade p ↔ w ∈ (flagsAt H i u (s r)).grade p) ∧
    (∀ w y, (modelAt H j v).h (a w) (a y) = (modelAt H i u).h w y) := by
  obtain ⟨z,hz⟩ := C.surj (s r)
  obtain ⟨hs,hg,hq⟩ := at_frame C H i u _ hi z hz
  obtain ⟨ht,hg',hq'⟩ := at_frame C H j v _ hj (C.act r z) (C.laws.target _ _ hz.symm)
  obtain ⟨ha,hb⟩ := arrow C H r z hz.symm
  rw [transition_at C b i j r hi hj z hz.symm]
  dsimp only
  refine ⟨fun p w ↦ ?_,fun p w ↦ ?_,fun w y ↦ ?_⟩
  · rw [ht,hs,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,ha]
  · rw [hg',hg,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,ha]
  · rw [hq',hq,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hb]

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (J : Window s t B D) (ho : IsOpenMap J.obj) (hc : J.RespectsArrows)

include ho hc in
/-- Over a double overlap the transition is independent of the arrow. -/
theorem transition_unique (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (i j : I) {x y : B}
    (hi : J.obj x ∈ U i) (hj : J.obj y ∈ U j) {r a : A}
    (rs : s r = J.obj x) (rt : t r = J.obj y) (aa : s a = J.obj x) (at' : t a = J.obj y) :
    transition C b i j r = transition C b i j a := by
  obtain ⟨z,hz⟩ := C.surj (J.obj x)
  have he : C.act r z = C.act a z := (C.trivialInertia J ho hc).same_endpoints C.laws
    (hc x y r rs rt) rs rt aa at' hz
  rw [transition_at C b i j r (by rwa [rs]) (by rwa [rt]) z (rs.trans hz.symm),
    transition_at C b i j a (by rwa [aa]) (by rwa [at']) z (aa.trans hz.symm), he]

/-- The double overlap of the given étale presentation. -/
abbrev Double := {p : B × B // J.base p.1 = J.base p.2}

variable (b)

/-- Transition on the double overlap of the coarse window. -/
def overlap (i j : I) (p : Double J) :=
  transition C b i j (J.overlap p.val.1 p.val.2 p.property).choose

include ho hc in
theorem overlap_eq (i j : I) (p : Double J)
    (hi : J.obj p.val.1 ∈ U i) (hj : J.obj p.val.2 ∈ U j) (r : A)
    (rs : s r = J.obj p.val.1) (rt : t r = J.obj p.val.2) :
    overlap C b J i j p = transition C b i j r := by
  have h := (J.overlap _ _ p.property).choose_spec
  exact transition_unique C J ho hc b i j hi hj h.1 h.2 rs rt

include ho hc in
/-- The isometries are locally constant on the double overlap itself. This
uses openness of the image of an open set of arrows on that overlap. -/
theorem overlap_germ (i j : I) (p : Double J)
    (hi : J.obj p.val.1 ∈ U i) (hj : J.obj p.val.2 ∈ U j) :
    ∀ᶠ w in 𝓝 p, overlap C b J i j w = overlap C b J i j p := by
  obtain ⟨r,rs,rt⟩ := J.overlap _ _ p.property
  let S := {a | transition C b i j a = transition C b i j r}
  have hr : r ∈ interior S := mem_interior_iff_mem_nhds.mpr
    (transition_germ C b i j r (by rwa [rs]) (by rwa [rt]))
  have op := J.openArrows_of_open ho C.charts.os C.charts.ht hc (interior S) isOpen_interior
  filter_upwards [op.eventually_mem (show ∃ a ∈ interior S, s a = J.obj p.val.1 ∧
      t a = J.obj p.val.2 from ⟨r,hr,rs,rt⟩),
    ((C.charts.ho i).preimage (J.cont.comp continuous_subtype_val.fst)).eventually_mem hi,
    ((C.charts.ho j).preimage (J.cont.comp continuous_subtype_val.snd)).eventually_mem hj]
    with w hw wi wj
  obtain ⟨a,ha,as',at'⟩ := hw
  rw [overlap_eq C b J ho hc i j w wi wj a as' at',overlap_eq C b J ho hc i j p hi hj r rs rt]
  exact (show a ∈ S from interior_subset ha)

include ho hc in
theorem overlap_unit (i : I) (x : B) (hx : J.obj x ∈ U i) :
    overlap C b J i i ⟨(x,x),rfl⟩ = LinearEquiv.refl ℂ _ :=
  (overlap_eq C b J ho hc i i _ hx hx (e (J.obj x)) (C.es _) (C.et _)).trans
    (transition_unit C b i _ hx)

include ho hc in
/-- Čech cocycle on every triple overlap of the actual window. -/
theorem overlap_comp (i j k : I) (x y z : B) (hxy : J.base x = J.base y)
    (hyz : J.base y = J.base z) (hi : J.obj x ∈ U i) (hj : J.obj y ∈ U j) (hk : J.obj z ∈ U k) :
    (overlap C b J i j ⟨(x,y),hxy⟩).trans (overlap C b J j k ⟨(y,z),hyz⟩) =
      overlap C b J i k ⟨(x,z),hxy.trans hyz⟩ := by
  obtain ⟨r,rs,rt⟩ := J.overlap _ _ hxy
  obtain ⟨a,as',at'⟩ := J.overlap _ _ hyz
  let p : Pairs s t := ⟨(r,a),rt.trans as'.symm⟩
  rw [overlap_eq C b J ho hc i j _ hi hj r rs rt,overlap_eq C b J ho hc j k _ hj hk a as' at',
    overlap_eq C b J ho hc i k _ hi hk (m.mul p) ((m.src p).trans rs) ((m.tgt p).trans at')]
  exact transition_comp C b i j k p (rs.symm ▸ hi) (rt.symm ▸ hj) (at'.symm ▸ hk)

variable {b}

/-- The descended cocycle respects both filtrations and the signed flat form. -/
theorem overlap_preserves (i j : I) (u : U i) (v : U j) (p : Double J)
    (hi : J.obj p.val.1 ∈ U i) (hj : J.obj p.val.2 ∈ U j) :
    let a := overlap C b J i j p
    let F := flagsAt H i u (J.obj p.val.1)
    let Y := flagsAt H j v (J.obj p.val.2)
    (∀ d w, a w ∈ Y.fil d ↔ w ∈ F.fil d) ∧ (∀ d w, a w ∈ Y.grade d ↔ w ∈ F.grade d) ∧
    (∀ w y, (modelAt H j v).h (a w) (a y) = (modelAt H i u).h w y) := by
  have h := (J.overlap _ _ p.property).choose_spec
  have h' := transition_preserves C H i j u v _ (h.1.symm ▸ hi) (h.2.symm ▸ hj)
  rw [h.1,h.2] at h'
  exact h'

variable (b) {Z : Type} [TopologicalSpace Z] {x y : Z → B}

include ho hc in
/-- Two continuous lifts of the same base map give locally constant changes
of coordinates, with no choice of a continuous lift to the arrow space. -/
theorem overlap_sections (i j : I) (hx : Continuous x) (hy : Continuous y)
    (hxy : ∀ z, J.base (x z) = J.base (y z))
    (hi : ∀ z, J.obj (x z) ∈ U i) (hj : ∀ z, J.obj (y z) ∈ U j) :
    IsLocallyConstant (fun z ↦ overlap C b J i j ⟨(x z,y z),hxy z⟩) := by
  let w : Z → Double J := fun z ↦ ⟨(x z,y z),hxy z⟩
  have hw : Continuous w := (hx.prodMk hy).subtype_mk _
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  exact hw.continuousAt.eventually (overlap_germ C b J ho hc i j (w z) (hi z) (hj z))

variable {b}

include ho hc in
/-- On each connected overlap the isometry at a single point compares the
whole filtered and graded variation along both lifts. -/
theorem overlap_parallel [PreconnectedSpace Z] (i j : I) (u : U i) (v : U j)
    (hx : Continuous x) (hy : Continuous y) (hxy : ∀ z, J.base (x z) = J.base (y z))
    (hi : ∀ z, J.obj (x z) ∈ U i) (hj : ∀ z, J.obj (y z) ∈ U j) (o z : Z) :
    let a := overlap C b J i j ⟨(x o,y o),hxy o⟩
    let F := flagsAt H i u (J.obj (x z))
    let Y := flagsAt H j v (J.obj (y z))
    (∀ d w, a w ∈ Y.fil d ↔ w ∈ F.fil d) ∧ (∀ d w, a w ∈ Y.grade d ↔ w ∈ F.grade d) ∧
    (∀ w r, (modelAt H j v).h (a w) (a r) = (modelAt H i u).h w r) := by
  have h := (overlap_sections C b J ho hc i j hx hy hxy hi hj).apply_eq_of_preconnectedSpace o z
  dsimp only at h ⊢
  rw [h]
  exact overlap_preserves C H J i j u v ⟨(x z,y z),hxy z⟩ (hi z) (hj z)

end Transitions
end Positive.Active.PureFrameTate
end

#print axioms Positive.Active.PureFrameTate.selected_variation
#print axioms Positive.Active.PureFrameTate.nonnegative
#print axioms Positive.Active.PureFrameTate.polarized
#print axioms Positive.Active.PureFrameTate.conjugate
#print axioms Positive.Active.PureFrameTate.flat_pairing
#print axioms Positive.Active.PureFrameTate.loop_isometry
#print axioms Positive.Active.PureFrameTate.grades_on_sheet
#print axioms Positive.Active.PureFrameTate.overlap_germ
#print axioms Positive.Active.PureFrameTate.overlap_unit
#print axioms Positive.Active.PureFrameTate.overlap_comp
#print axioms Positive.Active.PureFrameTate.overlap_parallel
