import Q478.PeriodTransport
import PositivePeriodChain
import PositivePeriodConnectedModels
import PositiveRETBundleTransport
import PositiveRETFrameContinuous
import PositiveRETFrameModels
import PositiveRETMapFull
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-!
# From centralizer transport to actions on the RET models

Use the open chart of pairs of composable arrows, with a specified continuous
composition. No condition on a coarse-space map is needed. All linear changes
are compared to the algebra equivalences of `PeriodTransport` before passing
to a good cover and then to a quotient of its frame group.
-/

open Q478.Hodge Q478.Hodge.PeriodTransport Filter Topology

noncomputable section
namespace Positive.TransportAdapter
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X R I G D E M : Type} [TopologicalSpace X] [TopologicalSpace R]
  [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M]
  {U : I → Set X} {f : I → X → D} {s t : R → X}

/-- Source and target together with the part of composition used by transport. -/
abbrev Pairs (s t : R → X) := {p : R × R // t p.1 = s p.2}

structure Composition (s t : R → X) where
  mul : Pairs s t → R
  cont : Continuous mul
  src : ∀ p, s (mul p) = s p.val.1
  tgt : ∀ p, t (mul p) = t p.val.2

/-- Analytic input on the original atlas. No frames or linear cocycle are specified. -/
structure Charts (G : Type) [Group G] [MulAction G D]
    (U : I → Set X) (f : I → X → D) (s t : R → X) : Prop where
  ho : ∀ i, IsOpen (U i)
  hf : ∀ i, chartContinuation G ((U i).domRestrict (f i))
  hs : Continuous s
  ht : Continuous t
  os : IsOpenMap s
  ot : IsOpenMap t
  change : ∀ i j r, s r ∈ U i → t r ∈ U j →
    ∃ g : G, ∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)

namespace Charts
variable (A : Charts G U f s t)

/-- Restrict both legs to a pair of charts. -/
def span (i j : I) : Span G ((U i).domRestrict (f i)) ((U j).domRestrict (f j))
    ↥(s ⁻¹' U i ∩ t ⁻¹' U j) where
  src r := ⟨s r.val, r.property.1⟩
  tgt r := ⟨t r.val, r.property.2⟩
  src_open := (A.os.domRestrict (((A.ho i).preimage A.hs).inter
    ((A.ho j).preimage A.ht))).codRestrict (fun r => r.property.1)
  tgt_open := (A.ot.domRestrict (((A.ho i).preimage A.hs).inter
    ((A.ho j).preimage A.ht))).codRestrict (fun r => r.property.2)
  src_cont := A.hf i
  tgt_cont := A.hf j
  changes r := by
    obtain ⟨g, hg⟩ := A.change i j r.val r.property.1 r.property.2
    exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

/-- The composite restricted to the open chart of composable pairs. -/
def compose (m : Composition s t) (i j k : I) (p : (A.span i j).Pairs (A.span j k)) :
    ↥(s ⁻¹' U i ∩ t ⁻¹' U k) :=
  let z : Pairs s t := ⟨(p.val.1.val, p.val.2.val), congrArg Subtype.val p.property⟩
  ⟨m.mul z, by
    change s (m.mul z) ∈ U i ∧ t (m.mul z) ∈ U k
    rw [m.src, m.tgt]
    exact ⟨p.val.1.property.1, p.val.2.property.2⟩⟩

/-- `PeriodCoord` also gives coordinates on the underlying module of the chart algebra. -/
def frame (F : PeriodCoord G E M U f) (i : I) :
    M ≃ₗ[ℝ] fibre ℝ E G ((U i).domRestrict (f i)) :=
  (F i).trans {
    toFun := fun u => ⟨u.val, u.property⟩
    invFun := fun u => ⟨u.val, u.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable (F : PeriodCoord G E M U f) {c : I → I → R → M ≃ₗ[ℝ] M}
  (hg : ∀ i j r, s r ∈ U i → t r ∈ U j → periodGerm F i j s t r (c i j r))
include hg

/-- Every matrix picked by `period_cocycle` acts by the intrinsic algebra transport. -/
theorem in_frame (i j : I) (r : ↥(s ⁻¹' U i ∩ t ⁻¹' U j)) (v : M) :
    (A.span i j).transport ℝ E r (frame F i v) = frame F j (c i j r.val v) := by
  obtain ⟨g, he, hr⟩ := hg i j r.val r.property.1 r.property.2
  apply Subtype.ext
  exact ((A.span i j).transport_apply ℝ E (r := r) (g := g)
    (continuous_subtype_val.continuousAt.eventually he) (frame F i v)).trans (hr v).symm

include A in
/-- Multiplicativity on the actual fibre product, even at points with inertia. -/
theorem matrices_comp (m : Composition s t) (z : Pairs s t) (i j k : I)
    (hi : s z.val.1 ∈ U i) (hj : t z.val.1 ∈ U j) (hk : t z.val.2 ∈ U k) :
    c j k z.val.2 * c i j z.val.1 = c i k (m.mul z) := by
  let p : (A.span i j).Pairs (A.span j k) :=
    ⟨(⟨z.val.1, hi, hj⟩, ⟨z.val.2, show s z.val.2 ∈ U j from z.property ▸ hj, hk⟩), Subtype.ext z.property⟩
  have hc : Continuous (A.compose m i j k) := by
    unfold compose
    apply Continuous.subtype_mk
    apply m.cont.comp
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
      (continuous_subtype_val.comp continuous_subtype_val.snd)
  let forget (w : (A.span i j).Pairs (A.span j k)) : Pairs s t :=
    ⟨(w.val.1.val, w.val.2.val), congrArg Subtype.val w.property⟩
  have h := (A.span i j).pair_cocycle ℝ E (A.span j k) (A.span i k)
    ((A.ht.comp continuous_subtype_val).subtype_mk _) (z := p) hc.continuousAt
    (Eventually.of_forall fun w => Subtype.ext (m.src (forget w)).symm)
    (Eventually.of_forall fun w => Subtype.ext (m.tgt (forget w)).symm)
  apply LinearEquiv.ext
  intro v
  apply (frame F k).injective
  have e := DFunLike.congr_fun h (frame F i v)
  rw [AlgEquiv.trans_apply, A.in_frame F hg, A.in_frame F hg, A.in_frame F hg] at e
  exact e

include A in
/-- Restriction along the unit section compares the germ with the trivial lift. -/
theorem matrices_unit (e : X → R) (he : Continuous e) (es : ∀ x, s (e x) = x)
    (et : ∀ x, t (e x) = x) (i : I) (x : X) (hi : x ∈ U i) : c i i (e x) = 1 := by
  have h := period_germ_pull F (he.continuousAt (x := x))
    (hg i i (e x) (by rwa [es]) (by rwa [et]))
  rw [show s ∘ e = id from funext es, show t ∘ e = id from funext et] at h
  exact period_germ_unique F (A.hf i) (show IsOpenMap (@id X) from fun S hS => by simpa using hS)
    hi (A.ho i) h
    ⟨1, Eventually.of_forall (fun _ => one_smul _ _), change_one F⟩

end Charts

/-- Laws on the space of composable pairs of an arrow and a point above its source. -/
structure ActionLaws {Y : Type} [TopologicalSpace Y] (s t : R → X) (e : X → R)
    (m : Composition s t) (q : Y → X) (act : R → Y → Y) : Prop where
  continuous : Continuous (fun p : {p : R × Y // s p.1 = q p.2} => act p.val.1 p.val.2)
  target : ∀ r y, s r = q y → q (act r y) = t r
  unit : ∀ y, act (e (q y)) y = y
  comp : ∀ p : Pairs s t, ∀ y, s p.val.1 = q y →
    act p.val.2 (act p.val.1 y) = act (m.mul p) y

/-- The arrow on the model is exactly the one used in `ret_frame_action`. -/
def modelArrow {J Q Y : Type} [Group Q] [TopologicalSpace Q] [TopologicalSpace Y]
    (Z : FiberBundleCore J X Q) (s t : R → X) (a : J → J → R → Q)
    (d : Z.TotalSpace ≃ₜ Y) (r : R) (y : Y) : Y :=
  d (retBundleArrow Z s t a r (d.symm y))

namespace Charts
variable (A : Charts G U f s t) (F : PeriodCoord G E M U f)
  {c : I → I → R → M ≃ₗ[ℝ] M}
  (hg : ∀ i j r, s r ∈ U i → t r ∈ U j → periodGerm F i j s t r (c i j r))
  [TopologicalSpace (M ≃ₗ[ℝ] M)] (B : FiberBundleCore I X (M ≃ₗ[ℝ] M))
  (hB : B.baseSet = U) {J : Type} {W : J → Set X} {u : ∀ i, W i → B.TotalSpace}
  {H : Subgroup (M ≃ₗ[ℝ] M)}
  (C : RetFrameCoord W u s t (retDeck B) (retBundleArrow B s t c) H)
  (hinj : ∀ z, Function.Injective (fun g => retDeck B g z))
include A hg hB hinj

/-- The good-cover coordinates retain the *specified* composition on the arrow space. -/
theorem frame_comp (m : Composition s t) (p : Pairs s t) (i j k : J)
    (hi : s p.val.1 ∈ W i) (hj : t p.val.1 ∈ W j) (hk : t p.val.2 ∈ W k) :
    C.ar j k p.val.2 * C.ar i j p.val.1 = C.ar i k (m.mul p) := by
  apply C.ar_comp hinj (ret_deck_laws B).2.1 i j k _ _ _ p.property.symm
    (m.src p) (m.tgt p) hi hj hk
  · intro g
    exact ret_bundle_arrow_deck B s t c _ g _
  · symm
    apply ret_bundle_arrow_comp B s t c _ _ _ p.property (m.src p) (m.tgt p)
    rw [hB]
    exact A.matrices_comp F hg m p

/-- Unit transport on the original frame bundle gives the unit in the good-cover group. -/
theorem frame_unit (hu : ∀ i x, B.proj (u i x) = x.val)
    (e : X → R) (he : Continuous e) (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x)
    (i : J) (x : X) (hi : x ∈ W i) : C.ar i i (e x) = 1 := by
  refine (C.ar_id hinj i i x (e x) (es x) (et x) hi hi ?_).trans
    (C.tr_one hinj (ret_deck_laws B).1 i x hi)
  refine ret_bundle_arrow_id B s t c _ ((es x).trans (et x).symm) ?_ _
    ((es x).trans (hu i ⟨x, hi⟩).symm)
  intro j hj
  rw [hB, es] at hj
  exact A.matrices_unit F hg e he es et j x hj

/-- On a model of any discrete quotient the action is continuous and respects
units and composition. This also applies to each finite étale model of `ret_frame_models`. -/
theorem quotient_action [DiscreteTopology (M ≃ₗ[ℝ] M)]
    (hu : ∀ i x, B.proj (u i x) = x.val)
    (har : ∀ i j, ContinuousOn (C.ar i j) (s ⁻¹' W i ∩ t ⁻¹' W j))
    (e : X → R) (he : Continuous e) (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x)
    (m : Composition s t) {Q Y : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace Y] (φ : H →* Q) (Z : FiberBundleCore J X Q) (hZ : Z.baseSet = W)
    (hcoord : ∀ i j x v, Z.coordChange i j x v = φ (C.tr i j x) * v)
    (q : Y → X) (d : Z.TotalSpace ≃ₜ Y) (hd : ∀ z, q (d z) = Z.proj z) :
    ActionLaws s t e m q (modelArrow Z s t (fun i j r => φ (C.ar i j r)) d) := by
  have hq (y : Y) : Z.proj (d.symm y) = q y := by rw [← hd, d.apply_symm_apply]
  constructor
  · apply d.continuous.comp
    apply ret_bundle_arrow_continuous_map Z (fun i j x => φ (C.tr i j x)) hcoord s t
      (fun i j r => φ (C.ar i j r)) A.hs A.ht _ _
      (fun p : {p : R × Y // s p.1 = q p.2} => p.val.1) (fun p => d.symm p.val.2)
      continuous_subtype_val.fst (d.symm.continuous.comp continuous_subtype_val.snd)
      (fun p => (hq p.val.2).trans p.property.symm)
    · rw [hZ]
      exact fun i j => (show Continuous φ from continuous_of_discreteTopology).comp_continuousOn
        (har i j)
    · rw [hZ]
      intro i j i' j' r hi hj hi' hj'
      rw [← map_mul, ← map_mul, C.ar_change hinj (ret_deck_laws B).2.1
        (fun y g a ha => ret_bundle_arrow_deck B s t c y g (u a ⟨s y, ha⟩))
        i j i' j' r hi hj hi' hj']
  · intro r y _
    exact hd _
  · intro y
    unfold modelArrow
    refine (congrArg d (ret_bundle_arrow_id Z s t _ _ ((es _).trans (et _).symm)
      ?_ (d.symm y) ((es _).trans (hq y).symm))).trans (d.apply_symm_apply y)
    intro i hi
    rw [hZ, es] at hi
    rw [A.frame_unit F hg B hB C hinj hu e he es et i _ hi, map_one]
  · intro p y _
    unfold modelArrow
    rw [d.symm_apply_apply]
    apply congrArg d
    apply ret_bundle_arrow_comp Z s t _ _ _ _ p.property (m.src p) (m.tgt p)
    rw [hZ]
    intro i j k hi hj hk
    rw [← map_mul, A.frame_comp F hg B hB C hinj m p i j k hi hj hk]

end Charts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ActionLaws

variable {S T V P P' : SchFT ℂ} {a b : T ⟶ S} {q : V ⟶ S}
    [Etale q.hom] [IsSeparated q.hom]
    {e : S.ratPt → T.ratPt} {m : Composition a.pt b.pt}
    {act : T.ratPt → V.ratPt → V.ratPt}
    (h : ActionLaws a.pt b.pt e m q.pt act)

include h in
/-- Fullness gives the morphism and étale faithfulness gives uniqueness even on
nonreduced test schemes. -/
theorem existsUnique_lift (r : P ⟶ T) (l : P ⟶ V) (hl : l ≫ q = r ≫ a) :
    ∃! v : P ⟶ V, v ≫ q = r ≫ b ∧ ∀ x : P.ratPt, v.pt x = act (r.pt x) (l.pt x) := by
  have hp (x : P.ratPt) : a.pt (r.pt x) = q.pt (l.pt x) := by
    rw [← SFT.pt_comp, ← SFT.pt_comp, hl]
  have hc : Continuous (fun x : P.ratPt => act (r.pt x) (l.pt x)) :=
    h.continuous.comp (((r.continuous_pt _).prodMk (l.continuous_pt _)).subtype_mk hp)
  obtain ⟨v, hv, hx⟩ := ret_full (r ≫ b) q _ hc (fun x => by
    rw [SFT.pt_comp, h.target _ _ (hp x)])
  refine ⟨v, ⟨hv, hx⟩, ?_⟩
  rintro w ⟨hw, hy⟩
  exact ret_faithful q w v (hw.trans hv.symm) (fun x => (hy x).trans (hx x).symm)

/-- The action on a family of arrows with a point of the model over its source. -/
def lift (r : P ⟶ T) (l : P ⟶ V) (hl : l ≫ q = r ≫ a) : P ⟶ V :=
  (h.existsUnique_lift r l hl).exists.choose

theorem lift_spec (r : P ⟶ T) (l : P ⟶ V) (hl : l ≫ q = r ≫ a) :
    h.lift r l hl ≫ q = r ≫ b ∧
      ∀ x : P.ratPt, (h.lift r l hl).pt x = act (r.pt x) (l.pt x) :=
  (h.existsUnique_lift r l hl).exists.choose_spec

/-- Naturality with respect to arbitrary change of test scheme. -/
theorem lift_natural (r : P ⟶ T) (l : P ⟶ V) (hl : l ≫ q = r ≫ a) (f : P' ⟶ P) :
    f ≫ h.lift r l hl = h.lift (f ≫ r) (f ≫ l) (by simp only [Category.assoc, hl]) := by
  apply ret_faithful q
  · rw [Category.assoc, (h.lift_spec _ _ _).1, (h.lift_spec _ _ _).1, Category.assoc]
  · intro x
    rw [SFT.pt_comp, (h.lift_spec _ _ _).2, (h.lift_spec _ _ _).2, SFT.pt_comp, SFT.pt_comp]

/-- The single algebraic arrow representing the action. -/
def arrow : pullback a q ⟶ V :=
  h.lift (pullback.fst a q) (pullback.snd a q) pullback.condition.symm

theorem arrow_lift (r : P ⟶ T) (l : P ⟶ V) (hl : l ≫ q = r ≫ a) :
    pullback.lift r l hl.symm ≫ h.arrow = h.lift r l hl := by
  apply ret_faithful q
  · unfold arrow
    rw [Category.assoc, (h.lift_spec _ _ _).1, (h.lift_spec _ _ _).1, pullback.lift_fst_assoc]
  · intro x
    unfold arrow
    rw [SFT.pt_comp, (h.lift_spec _ _ _).2, (h.lift_spec _ _ _).2,
      ← SFT.pt_comp, ← SFT.pt_comp, pullback.lift_fst, pullback.lift_snd]

/-- A unit acts by the identity as a morphism. -/
theorem lift_unit (r : P ⟶ T) (l : P ⟶ V) (hl : l ≫ q = r ≫ a) (hr : r ≫ b = l ≫ q)
    (hu : ∀ x : P.ratPt, r.pt x = e (q.pt (l.pt x))) : h.lift r l hl = l := by
  apply ret_faithful q _ _ ((h.lift_spec r l hl).1.trans hr)
  intro x
  rw [(h.lift_spec _ _ _).2, hu, h.unit]

/-- Respect for the specified composition, as equality of scheme morphisms over
any test scheme. The three arrows need only realize the given composite on points. -/
theorem lift_comp (r u v : P ⟶ T) (l : P ⟶ V) (hl : l ≫ q = r ≫ a)
    (hru : r ≫ b = u ≫ a) (hs : v ≫ a = r ≫ a) (ht : v ≫ b = u ≫ b)
    (hv : ∀ x : P.ratPt, v.pt x = m.mul ⟨(r.pt x, u.pt x),
      show b.pt (r.pt x) = a.pt (u.pt x) by rw [← SFT.pt_comp, ← SFT.pt_comp, hru]⟩) :
    h.lift u (h.lift r l hl) ((h.lift_spec r l hl).1.trans hru) =
      h.lift v l (hl.trans hs.symm) := by
  apply ret_faithful q
  · rw [(h.lift_spec _ _ _).1, (h.lift_spec _ _ _).1, ht]
  · intro x
    rw [(h.lift_spec _ _ _).2, (h.lift_spec _ _ _).2, (h.lift_spec _ _ _).2, hv]
    exact h.comp ⟨(r.pt x, u.pt x), by
      change b.pt (r.pt x) = a.pt (u.pt x)
      rw [← SFT.pt_comp, ← SFT.pt_comp, hru]⟩ (l.pt x) (by
        change a.pt (r.pt x) = q.pt (l.pt x)
        rw [← SFT.pt_comp, ← SFT.pt_comp, hl])

end ActionLaws

namespace Charts

variable (A : Charts G U f s t) (F : PeriodCoord G E M U f)

/-- Explicit coordinate matrix of the transport used to produce a `periodGerm`. -/
def matrix (i j : I) (r : ↥(s ⁻¹' U i ∩ t ⁻¹' U j)) : M ≃ₗ[ℝ] M :=
  ((frame F i).trans ((A.span i j).transport ℝ E r).toLinearEquiv).trans (frame F j).symm

theorem matrix_germ (i j : I) (r : R) (hi : s r ∈ U i) (hj : t r ∈ U j) :
    periodGerm F i j s t r (A.matrix F i j ⟨r, hi, hj⟩) := by
  obtain ⟨g, he⟩ := A.change i j r hi hj
  refine ⟨g, he, fun v => ?_⟩
  let z : ↥(s ⁻¹' U i ∩ t ⁻¹' U j) := ⟨r, hi, hj⟩
  change (frame F j ((frame F j).symm ((A.span i j).transport ℝ E z (frame F i v)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  have h := (continuous_subtype_val.continuousAt (x := z)).eventually
    (show ∀ᶠ y in 𝓝 z.val, g • f i (s y) = f j (t y) from he)
  exact (A.span i j).transport_apply ℝ E (r := z) (g := g) h (frame F i v)

/-- Interpret a point of the RET covering as a linear frame on the actual chart algebra. -/
def readFrame [TopologicalSpace (M ≃ₗ[ℝ] M)] (B : FiberBundleCore I X (M ≃ₗ[ℝ] M))
    (i : I) (z : B.TotalSpace) : M ≃ₗ[ℝ] fibre ℝ E G ((U i).domRestrict (f i)) :=
  (B.localTriv i z).2.trans (frame F i)

end Charts

open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.Geo

/-- Starting from analytic lifts and pointwise orbits, construct the covering of frames,
identify its action in *every* chart and obtain actions on every finite quotient model.
Saturated connectedness is only used to choose a single model vector space. -/
theorem connected_actions {G D E I : Type} [Group G] [Countable G] [MulAction G D]
    [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    {X R : SchFT ℂ} [IsAffine X.X] [IsQuasiProjective R.π]
    (hn : ∀ x : R.X, IsDomain (R.X.Os x) ∧ IsIntegrallyClosed (R.X.Os x))
    {U : I → Set X.ratPt} {f : I → X.ratPt → D}
    (s t : R ⟶ X) (hos : IsOpenMap (s.pt : R.ratPt → X.ratPt))
    (hot : IsOpenMap (t.pt : R.ratPt → X.ratPt))
    (ho : ∀ i, IsOpen (U i)) (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
    (hnX : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    (hc : ∀ i, IsConnected (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (e : X.ratPt → R.ratPt) (he : Continuous e) (es : ∀ x, s.pt (e x) = x)
    (et : ∀ x, t.pt (e x) = x) (m : Composition s.pt t.pt)
    (hh : ∀ k, ∀ y, HolAt ((U k).domRestrict (f k)) y) (i₀ : I)
    (hsat : ∀ V : Set X.ratPt, IsClopen V → (∀ r, s.pt r ∈ V ↔ t.pt r ∈ V) →
      V.Nonempty → V = Set.univ)
    (orbit : ∀ i j (y : R.ratPt), s.pt y ∈ U i → t.pt y ∈ U j →
      ∃ g : G, g • f i (s.pt y) = f j (t.pt y)) :
    let M := ↥(centralSpace ℝ E (chartFixers G ((U i₀).domRestrict (f i₀))))
    ∀ [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)],
    ∃ (A : Charts G U f s.pt t.pt) (F : PeriodCoord G E M U f)
      (c : I → I → R.ratPt → M ≃ₗ[ℝ] M) (B : FiberBundleCore I X.ratPt (M ≃ₗ[ℝ] M)),
      B.baseSet = U ∧ IsCoveringMap B.proj ∧ Function.Surjective B.proj ∧
      (∀ i j (r : R.ratPt), s.pt r ∈ U i → t.pt r ∈ U j →
        periodGerm F i j s.pt t.pt r (c i j r)) ∧
      (∀ i j (r : R.ratPt) (hi : s.pt r ∈ U i) (hj : t.pt r ∈ U j) (z : B.TotalSpace),
        s.pt r = B.proj z → ∀ v,
        (A.span i j).transport ℝ E ⟨r, hi, hj⟩ (Charts.readFrame F B i z v) =
          Charts.readFrame F B j (retBundleArrow B s.pt t.pt c r z) v) ∧
    ∃ (n : ℕ) (W : Fin n → Set X.ratPt) (u : ∀ i, W i → B.TotalSpace)
      (H : Subgroup (M ≃ₗ[ℝ] M))
      (C : RetFrameCoord W u s.pt t.pt (retDeck B) (retBundleArrow B s.pt t.pt c) H),
      SA.GoodCover Set.univ W ∧ (∀ i, Continuous (u i)) ∧ (∀ i x, B.proj (u i x) = x.val) ∧
      Group.FG H ∧ (∀ i j, ContinuousOn (C.tr i j) (W i ∩ W j)) ∧
      (∀ i j, ContinuousOn (C.ar i j) (s.pt ⁻¹' W i ∩ t.pt ⁻¹' W j)) ∧
      ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (φ : H →* Q),
        ∃ (Z : FiberBundleCore (Fin n) X.ratPt Q) (V : SchFT ℂ) (q : V ⟶ X)
          (d : Z.TotalSpace ≃ₜ V.ratPt),
          Z.baseSet = W ∧ (∀ i j x v, Z.coordChange i j x v = φ (C.tr i j x) * v) ∧
          IsFinite q.hom ∧ Etale q.hom ∧ Surjective q.hom ∧ (∀ z, q.pt (d z) = Z.proj z) ∧
          ActionLaws s.pt t.pt e m q.pt (modelArrow Z s.pt t.pt (fun i j r => φ (C.ar i j r)) d) := by
  have : IsQuasiProjective X.π := IsQuasiProjective.of_affine X.π
  let A : Charts G U f s.pt t.pt := ⟨ho,
    fun i => ret_chart_continuation_general X hnX hz (ho i) (hc i) hs (hh i),
    s.continuous_pt _, t.continuous_pt _, hos, hot, period_raw_orbit hz hn s t ho hs hh orbit⟩
  intro M top disc
  obtain ⟨F⟩ := period_connected_coord (E := E) A.hf ho A.hs A.ht hos hot A.change i₀
    (period_chain ho hc hU e es et hsat i₀)
  obtain ⟨tr, c, htr, h1, hm, hct, hchange, hid, hg⟩ :=
    period_cocycle (M := M) F s.pt t.pt e ho A.hs A.ht hos he es et A.hf
      (fun i j r hi hj => ⟨_, A.matrix_germ F i j r hi hj⟩)
  obtain ⟨B, hB, hcoord, h, hf, ha, hover, hinj, htrans, hL, hcont, hone, hmul, hel, _⟩ :=
    ret_bundle_transport U ho hU tr htr h1 hm s.pt t.pt c A.hs A.ht hct hchange e es et hid
  refine ⟨A, F, c, B, hB, h, hf, hg, ?_, ?_⟩
  · intro i j r hi hj z hz v
    have hc' := ret_bundle_arrow_chart B tr hcoord s.pt t.pt c (by rw [hB]; exact hchange)
      r z hz i j (by rwa [hB]) (by rwa [hB])
    unfold Charts.readFrame
    rw [hc']
    exact A.in_frame F hg i j ⟨r, hi, hj⟩ ((B.localTriv i z).2 v)
  obtain ⟨n, W, u, H, C, hW, hu, hproj, hfg, htr', har, hmodels⟩ :=
    ret_frame_models hnX s t B.proj h hf (retDeck B) ha hover hinj htrans
      (retBundleArrow B s.pt t.pt c) hL hcont hone hmul e es et hel
  refine ⟨n, W, u, H, C, hW, hu, hproj, hfg, htr', har, ?_⟩
  intro Q _ _ _ _ φ
  obtain ⟨Z, V, q, d, hZ, hv, hfin, het, hsur, hd⟩ := hmodels Q φ
  exact ⟨Z, V, q, d, hZ, hv, hfin, het, hsur, hd,
    A.quotient_action (M := M) F hg B hB C hinj hproj har e he es et m φ Z hZ hv q.pt d hd⟩

#print axioms Charts.matrices_comp
#print axioms Charts.quotient_action
#print axioms ActionLaws.lift_natural
#print axioms ActionLaws.lift_unit
#print axioms ActionLaws.lift_comp
#print axioms ActionLaws.arrow_lift
#print axioms connected_actions
end Positive.TransportAdapter
