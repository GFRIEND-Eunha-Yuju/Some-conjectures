import PeriodLocal
import PathGeneration
import TransportAdapter

/-!
# Lemma 4.1 on analytic open sets. From germs to real centralizer frames

At a germ use its whole stabilizer in the marking group. Conjugation on the commutant
is independent of a representative. Analytic continuation identifies this algebra with
that of each connected lift chart. The principal covering uses the discrete group of all
linear frames of a single such real space, with no freeness required of the period action.
-/

noncomputable section
open Filter Topology Set Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.TransportAdapter Positive.PathGeneration
namespace Q478.Twelve.PeriodFrames
open PeriodLocal

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {E G Y V B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [MulAction G Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {M : Model E G Y V B} {S : Set E}

section Germs
variable (W : Type) [AddCommGroup W] [Module ℝ W] [DistribMulAction G W]
  [SMulCommClass G ℝ W]

/-- The intrinsic real algebra at a germ. The group fixes the germ, not only its value. -/
def centralizer (p : M.Point) : Subalgebra ℝ (Module.End ℝ W) :=
  fibre ℝ W G (fun _ : Unit ↦ p)

theorem mem_centralizer (p : M.Point) (u : Module.End ℝ W) :
    u ∈ centralizer W p ↔ ∀ g ∈ MulAction.stabilizer G p, ∀ w, u (g • w) = g • u w :=
  ⟨fun h g hg ↦ h g (fun _ ↦ hg), fun h g hg ↦ h g (hg ())⟩

variable [Countable G] [CompleteSpace E] [CompleteSpace V] {p q r : M.Point}

private def sameBase (h : M.proj p = M.proj q) :
    Span G (fun _ : Unit ↦ p) (fun _ : Unit ↦ q) Unit where
  src := id
  tgt := id
  src_open := fun _ _ ↦ by simp
  tgt_open := fun _ _ ↦ by simp
  src_cont _ _ _ hn he _ := he _ hn.choose_spec
  tgt_cont _ _ _ hn he _ := he _ hn.choose_spec
  changes _ := by
    obtain ⟨g, hg⟩ := (M.proj_eq_iff q p).mp h.symm
    exact ⟨g, Eventually.of_forall fun _ ↦ hg⟩

/-- Change of germ over the same object, using only the equality of base points. -/
def compareGerms (h : M.proj p = M.proj q) : centralizer W p ≃ₐ[ℝ] centralizer W q :=
  (sameBase h).transport ℝ W ()

/-- All representatives give the same map on the centralizer, including at inertia. -/
theorem compareGerms_apply (h : M.proj p = M.proj q) {g : G} (hg : g • p = q)
    (u : centralizer W p) : (compareGerms W h u).val = conjugateLinear g u.val :=
  (sameBase h).transport_apply ℝ W (r := ()) (g := g) (Eventually.of_forall fun _ ↦ hg) u

theorem compareGerms_id (p : M.Point) :
    compareGerms W (rfl : M.proj p = M.proj p) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  rw [compareGerms_apply W rfl (one_smul G p)]
  apply LinearMap.ext
  intro v
  change (1 : G) • u.val ((1 : G)⁻¹ • v) = u.val v
  simp

theorem compareGerms_comp (h : M.proj p = M.proj q) (k : M.proj q = M.proj r) :
    (compareGerms W h).trans (compareGerms W k) = compareGerms W (h.trans k) := by
  obtain ⟨a, ha⟩ := (M.proj_eq_iff q p).mp h.symm
  obtain ⟨b, hb⟩ := (M.proj_eq_iff r q).mp k.symm
  change a • p = q at ha
  change b • q = r at hb
  have hc : (b * a) • p = r := by rw [mul_smul, ha, hb]
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  rw [AlgEquiv.trans_apply, compareGerms_apply W k hb, compareGerms_apply W h ha,
    compareGerms_apply W (h.trans k) hc]
  apply LinearMap.ext
  intro v
  change b • a • u.val (a⁻¹ • b⁻¹ • v) = (b * a) • u.val ((b * a)⁻¹ • v)
  rw [mul_inv_rev, mul_smul, mul_smul]

end Germs

/-- An open cover by connected solution patches indexed by their centres. -/
structure Patches (M : Model E G Y V B) (S : Set E) where
  baseOpen : IsOpen S
  U : S → Set S
  F : S → E → Y
  mem : ∀ i, i ∈ U i
  op : ∀ i, IsOpen (U i)
  conn : ∀ i, IsConnected (U i)
  sol : ∀ i, ∀ x ∈ U i, M.Sol (F i) x.val

namespace Patches

/-- No compatibility of the chosen solution germs is required. -/
def ofSol [CompleteSpace V] (ho : IsOpen S) (hs : ∀ x ∈ S, ∃ F, M.Sol F x) : Patches M S := by
  let _ : LocallyPathConnectedSpace S := ho.locallyPathConnectedSpace
  choose F hF using (fun x : S ↦ hs x.val x.property)
  choose U hU hsol using fun x : S ↦ (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (show {y : S | M.Sol (F x) y.val} ∈ 𝓝 x from
      continuous_subtype_val.continuousAt.eventually (hF x).near)
  exact ⟨ho, U, F, fun i ↦ (hU i).2.1, fun i ↦ (hU i).1,
    fun i ↦ (hU i).2.2, fun i _ h ↦ hsol i h⟩

variable (P : Patches M S)

def f (i x : S) : Y := P.F i x.val

def point (i x : S) (hx : x ∈ P.U i) := M.branch (P.F i) x.val (P.sol i x hx)

theorem cover (x : S) : ∃ i, x ∈ P.U i := ⟨x, P.mem x⟩

/-- The germs in a connected patch have exactly the common stabilizer of all lift values. -/
theorem fixers (i x : S) (hx : x ∈ P.U i) :
    chartFixers G ((P.U i).domRestrict (P.f i)) =
      ↑(MulAction.stabilizer G (P.point i x hx)) := by
  ext g
  rw [SetLike.mem_coe, point, M.germ_stabilizer]
  let D := Subtype.val '' P.U i
  have hd : IsOpen D := P.baseOpen.isOpenMap_subtype_val _ (P.op i)
  have hxd : x.val ∈ D := ⟨x, hx, rfl⟩
  constructor
  · intro h
    filter_upwards [hd.eventually_mem hxd] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact h ⟨z, hz⟩
  · intro h z
    have ha : AnalyticOnNhd ℂ (fun y ↦ M.coord (g • P.F i y)) D := by
      rintro _ ⟨y, hy, rfl⟩
      exact ((P.sol i y hy).translate g).1
    have hb : AnalyticOnNhd ℂ (M.coord ∘ P.F i) D := by
      rintro _ ⟨y, hy, rfl⟩
      exact (P.sol i y hy).1
    have hc := (P.conn i).image Subtype.val continuous_subtype_val.continuousOn
    exact M.inj (ha.eqOn_of_preconnected_of_eventuallyEq hb hc.isPreconnected hxd
      (h.mono fun _ hy ↦ congrArg M.coord hy) (show z.val.val ∈ D from ⟨z.val, z.property, rfl⟩))

theorem continuation (i : S) : chartContinuation G ((P.U i).domRestrict (P.f i)) := by
  intro g W hw hn he
  obtain ⟨x, hx⟩ := hn
  rw [P.fixers i x.val x.property, SetLike.mem_coe, point, M.germ_stabilizer]
  have ho := P.baseOpen.isOpenMap_subtype_val _ ((P.op i).isOpenMap_subtype_val _ hw)
  filter_upwards [ho.eventually_mem (show x.val.val ∈ _ from ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩)] with y hy
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
  exact he z hz

variable (W : Type) [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]

/-- The identification takes place inside the same endomorphism algebra. -/
theorem fibre_eq (i x : S) (hx : x ∈ P.U i) :
    fibre ℝ W G ((P.U i).domRestrict (P.f i)) = centralizer W (P.point i x hx) := by
  ext u
  rw [mem_centralizer]
  change commutesWith (chartFixers G ((P.U i).domRestrict (P.f i))) u ↔ _
  rw [P.fixers i x hx]
  rfl

end Patches

/-! ## Open arrows in local analytic coordinates -/

section Arrows
variable {R Z : Type} [TopologicalSpace R] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {s t : R → S}

/-- Near each arrow a Banach parameter covers the neighbourhood filter and both legs
are analytic in this parameter. The only matching hypothesis is in the coarse target. -/
structure AnalyticArrows (M : Model E G Y V B) (Z : Type)
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (s t : R → S) : Prop where
  hs : Continuous s
  ht : Continuous t
  os : IsOpenMap s
  ot : IsOpenMap t
  orbit : ∀ r, M.coarse (s r).val = M.coarse (t r).val
  param : ∀ r, ∃ (z : Z) (u : Z → R) (a b : Z → E), u z = r ∧ map u (𝓝 z) = 𝓝 r ∧
    AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧
    (∀ᶠ w in 𝓝 z, a w = (s (u w)).val ∧ b w = (t (u w)).val)

omit [NormedSpace ℂ Z] in
/-- An open subspace has a local retraction mapping the ambient neighbourhood filter
onto the subspace neighbourhood filter. -/
private theorem retract {T : Set Z} (ho : IsOpen T) (r : T) :
    ∃ u : Z → T, u r.val = r ∧ map u (𝓝 r.val) = 𝓝 r ∧
      ∀ᶠ w in 𝓝 r.val, w = (u w).val := by
  classical
  let u : Z → T := fun z ↦ if h : z ∈ T then ⟨z, h⟩ else r
  have hu (x : T) : u x.val = x := by simp [u, x.property]
  refine ⟨u, hu r, ?_, ?_⟩
  · rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq r, map_map,
      show u ∘ Subtype.val = id from funext hu, map_id]
  · filter_upwards [ho.eventually_mem r.property] with y hy
    exact (congrArg Subtype.val (hu ⟨y, hy⟩)).symm

/-- In particular, an ordinary analytic groupoid on open subsets gives these arrows. -/
theorem AnalyticArrows.ofOpen {T : Set Z} (ho : IsOpen T) {s t : T → S}
    (os : IsOpenMap s) (ot : IsOpenMap t)
    (a b : Z → E) (ha : AnalyticOnNhd ℂ a T) (hb : AnalyticOnNhd ℂ b T)
    (es : ∀ r : T, a r.val = (s r).val) (et : ∀ r : T, b r.val = (t r).val)
    (h : ∀ r, M.coarse (s r).val = M.coarse (t r).val) : AnalyticArrows M Z s t := by
  refine ⟨?_, ?_, os, ot, h, fun r ↦ ?_⟩
  · apply continuous_induced_rng.mpr
    rw [show Subtype.val ∘ s = T.domRestrict a from (funext es).symm]
    exact continuousOn_iff_continuous_domRestrict.mp ha.continuousOn
  · apply continuous_induced_rng.mpr
    rw [show Subtype.val ∘ t = T.domRestrict b from (funext et).symm]
    exact continuousOn_iff_continuous_domRestrict.mp hb.continuousOn
  · obtain ⟨u, hu, hm, he⟩ := retract ho r
    refine ⟨r.val, u, a, b, hu, hm, ha _ r.property, hb _ r.property, ?_⟩
    exact he.mono fun w hw ↦ ⟨(congrArg a hw).trans (es _), (congrArg b hw).trans (et _)⟩

theorem AnalyticArrows.identity (M : Model E G Y V B) (ho : IsOpen S) :
    AnalyticArrows M E (@id S) id :=
  .ofOpen ho (fun _ h ↦ by simpa using h) (fun _ h ↦ by simpa using h)
    id id (fun _ _ ↦ analyticAt_id) (fun _ _ ↦ analyticAt_id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

variable [CompleteSpace E] [CompleteSpace Z] [CompleteSpace V] [Countable G]

/-- Baire and the identity theorem on a connected parameter neighbourhood give a
constant group element on the arrow germ. No arrow transition is supplied. -/
theorem AnalyticArrows.change (A : AnalyticArrows M Z s t) (r : R)
    {F H : E → Y} (hF : M.Sol F (s r).val) (hH : M.Sol H (t r).val) :
    ∃ g : G, ∀ᶠ y in 𝓝 r, g • F (s y).val = H (t y).val := by
  obtain ⟨z, u, a, b, hu, hm, ha, hb, he⟩ := A.param r
  have h₁ : M.Sol F (a z) := by rw [he.self_of_nhds.1, hu]; exact hF
  have h₂ : M.Sol H (b z) := by rw [he.self_of_nhds.2, hu]; exact hH
  have hn : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ a w ∧ AnalyticAt ℂ b w ∧
      M.Sol F (a w) ∧ M.Sol H (b w) ∧ M.coarse (a w) = M.coarse (b w) := by
    filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt,
      ha.continuousAt.eventually h₁.near, hb.continuousAt.eventually h₂.near, he]
      with w hw hw' hf hh h
    exact ⟨hw, hw', hf, hh, by rw [h.1, h.2, A.orbit]⟩
  obtain ⟨D, ⟨ho, hz, hc⟩, hd⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
    (show {w | _} ∈ 𝓝 z from hn)
  let _ : BaireSpace D := ho.baireSpace
  have hf (g : G) : AnalyticOnNhd ℂ (fun w ↦ M.coord (g • F (a w))) D :=
    fun _ h ↦ ((hd h).2.2.1.translate g).1.comp (hd h).1
  have hh : AnalyticOnNhd ℂ (fun w ↦ M.coord (H (b w))) D :=
    fun _ h ↦ (hd h).2.2.2.1.1.comp (hd h).2.1
  obtain ⟨g, hg⟩ := exists_analytic_change ho hc hf hh (fun w hw ↦ by
    obtain ⟨_, _, h, k, e⟩ := hd hw
    obtain ⟨g, hg⟩ := (M.orbit _ _).mp (k.2.self_of_nhds.trans (h.2.self_of_nhds.trans e).symm)
    exact ⟨g, congrArg M.coord hg⟩)
  refine ⟨g, ?_⟩
  rw [← hm, eventually_map]
  filter_upwards [ho.eventually_mem hz, he] with w hw hw'
  rw [← hw'.1, ← hw'.2]
  exact M.inj (hg hw)

/-- The analytic input to intrinsic transport, derived on all the chosen patches. -/
theorem Patches.charts (P : Patches M S) (A : AnalyticArrows M Z s t) :
    Charts G P.U P.f s t :=
  ⟨P.op, P.continuation, A.hs, A.ht, A.os, A.ot,
    fun i j r hi hj ↦ A.change r (P.sol i _ hi) (P.sol j _ hj)⟩

end Arrows

/-! ## A principal covering on the actual spaces of frames -/

/-- Discrete topology for parallel frames, local to this file. -/
local instance discreteGL (N : Type) [AddCommGroup N] [Module ℝ N] :
    TopologicalSpace (N ≃ₗ[ℝ] N) := ⊥

local instance discreteGL_spec (N : Type) [AddCommGroup N] [Module ℝ N] :
    DiscreteTopology (N ≃ₗ[ℝ] N) := ⟨rfl⟩

section Frames
variable {I X R : Type} [TopologicalSpace X] [TopologicalSpace R]
  {U : I → Set X} {f : I → X → Y} {s t : R → X} {e : X → R} {m : Composition s t}

/-- All data of the principal frame covering. `in_chart` reads the arrow as the
intrinsic equivalence of centralizer algebras in every pair of local charts. -/
structure FrameCover (G W N : Type) [Group G] [MulAction G Y] [AddCommGroup W]
    [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] [AddCommGroup N] [Module ℝ N]
    (U : I → Set X) (f : I → X → Y) (s t : R → X) (e : X → R) (m : Composition s t) where
  charts : Charts G U f s t
  he : Continuous e
  es : ∀ x, s (e x) = x
  et : ∀ x, t (e x) = x
  F : PeriodCoord G W N U f
  c : I → I → R → N ≃ₗ[ℝ] N
  germ : ∀ i j r, s r ∈ U i → t r ∈ U j → periodGerm F i j s t r (c i j r)
  Z : FiberBundleCore I X (N ≃ₗ[ℝ] N)
  base : Z.baseSet = U
  coord : ∃ tr : I → I → X → N ≃ₗ[ℝ] N, ∀ i j x v, Z.coordChange i j x v = tr i j x * v
  covering : IsCoveringMap Z.proj
  surj : Function.Surjective Z.proj
  deck : Deck Z.proj (retDeck Z)
  equivariant : Equivariant Z.proj (retDeck Z) s (retBundleArrow Z s t c)
  laws : ActionLaws s t e m Z.proj (retBundleArrow Z s t c)
  in_chart : ∀ i j r (hi : s r ∈ U i) (hj : t r ∈ U j) z, s r = Z.proj z → ∀ v,
    (charts.span i j).transport ℝ W ⟨r, hi, hj⟩ (Charts.readFrame F Z i z v) =
      Charts.readFrame F Z j (retBundleArrow Z s t c r z) v

namespace FrameCover
variable {W N : Type} [AddCommGroup W] [Module ℝ W] [DistribMulAction G W]
  [SMulCommClass G ℝ W] [AddCommGroup N] [Module ℝ N]

/-- From chart continuation and local changes alone. All cocycles and action laws,
including the multiplication law on composable pairs, are derived here. -/
theorem exists_of_charts (A : Charts G U f s t) (hU : ∀ x, ∃ i, x ∈ U i)
    (F : PeriodCoord G W N U f) (he : Continuous e)
    (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x) (m : Composition s t) :
    Nonempty (FrameCover G W N U f s t e m) := by
  obtain ⟨tr, c, htr, h1, hm, hct, hchange, hid, hg⟩ :=
    period_cocycle F s t e A.ho A.hs A.ht A.os he es et A.hf
      (fun i j r hi hj ↦ ⟨_, A.matrix_germ F i j r hi hj⟩)
  obtain ⟨Z, hZ, hcoord, h, hf, ha, hover, hinj, htrans, hL, hcont, hone, hmul, hel, heq⟩ :=
    ret_bundle_transport U A.ho hU tr htr h1 hm s t c A.hs A.ht hct hchange e es et hid
  refine ⟨⟨A, he, es, et, F, c, hg, Z, hZ, ⟨tr, hcoord⟩, h, hf,
    ⟨ha, hover, hinj, htrans, hone, hmul⟩, fun r g z _ ↦ heq r g z,
    ⟨?_, fun r z hz ↦ hL r z hz.symm, fun y ↦ hel _ y rfl, ?_⟩, ?_⟩⟩
  · exact hcont _ _ continuous_subtype_val.fst continuous_subtype_val.snd
      (fun p ↦ p.property.symm)
  · intro p y _
    apply ret_bundle_arrow_comp Z s t c _ _ _ p.property (m.src p) (m.tgt p)
    rw [hZ]
    exact A.matrices_comp F hg m p
  · intro i j r hi hj z hz v
    have hc := ret_bundle_arrow_chart Z tr hcoord s t c (by rw [hZ]; exact hchange)
      r z hz i j (by rwa [hZ]) (by rwa [hZ])
    unfold Charts.readFrame
    rw [hc]
    exact A.in_frame F hg i j ⟨r, hi, hj⟩ ((Z.localTriv i z).2 v)

variable (C : FrameCover G W N U f s t e m)

/-- Transport of frames on a specified arrow. -/
abbrev act := retBundleArrow C.Z s t C.c

theorem slides : Slides C.Z.proj s C.act := by
  apply slides_of_continuous C.covering C.charts.hs
  exact C.laws.continuous.comp (continuous_subtype_val.subtype_mk fun z ↦ z.property.symm)

/-- The subgroup from actual based routes, with the unquotiented frame group. -/
def loopGroup (b : C.Z.TotalSpace) : Subgroup (N ≃ₗ[ℝ] N) :=
  C.deck.loopGroup C.equivariant b

/-- Any change of lift, without privileging the choices used for the matrices. -/
theorem read_conjugate (i j : I) (r : R) (hi : s r ∈ U i) (hj : t r ∈ U j)
    (z : C.Z.TotalSpace) (hz : s r = C.Z.proj z)
    {g : G} (hg : ∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)) (v : N) :
    (Charts.readFrame C.F C.Z j (C.act r z) v).val =
      conjugateLinear g (Charts.readFrame C.F C.Z i z v).val := by
  unfold act
  rw [← C.in_chart i j r hi hj z hz v]
  have hh := (continuous_subtype_val.continuousAt
    (x := (⟨r, hi, hj⟩ : ↥(s ⁻¹' U i ∩ t ⁻¹' U j)))).eventually hg
  exact (C.charts.span i j).transport_apply ℝ W (g := g) (r := ⟨r, hi, hj⟩) hh _

/-- The right change of reference frame is precisely the inverse of the deck label. -/
theorem read_deck (i : I) (z : C.Z.TotalSpace) (d : N ≃ₗ[ℝ] N) (v : N) :
    Charts.readFrame C.F C.Z i (retDeck C.Z d z) v = Charts.readFrame C.F C.Z i z (d⁻¹ v) := by
  obtain ⟨tr, htr⟩ := C.coord
  change Charts.frame C.F i (C.Z.coordChange (C.Z.indexAt z.1) i z.1
    ((show N ≃ₗ[ℝ] N from z.2) * d⁻¹) v) =
    Charts.frame C.F i (C.Z.coordChange (C.Z.indexAt z.1) i z.1 (show N ≃ₗ[ℝ] N from z.2) (d⁻¹ v))
  rw [htr, htr]
  rfl

end FrameCover
end Frames

section Solutions
variable {R Z : Type} [TopologicalSpace R] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {s t : R → S} {e : S → R} {m : Composition s t}
  (W : Type) [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]

/-- Connectedness of the orbit space, expressed using saturated clopen sets. -/
def SaturatedConnected {X : Type} [TopologicalSpace X] (s t : R → X) : Prop :=
  ∀ U : Set X, IsClopen U → (∀ r, s r ∈ U ↔ t r ∈ U) → U.Nonempty → U = univ

namespace Patches
variable (P : Patches M S)

/-- Use the actual real centralizer at the chosen germ as the common vector space. -/
abbrev Space (i : S) := ↥(centralizer W (P.point i i (P.mem i)))

variable [CompleteSpace E] [CompleteSpace V] [Countable G] [CompleteSpace Z]

/-- The analytic frame covering. Saturated connectedness is needed here only to
obtain one common frame group. The group may have arbitrary germ stabilizers. -/
theorem exists_frames (A : AnalyticArrows M Z s t) (he : Continuous e)
    (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x) (m : Composition s t)
    (hc : SaturatedConnected s t) (i₀ : S) :
    Nonempty (FrameCover G W (P.Space W i₀) P.U P.f s t e m) := by
  have H := P.charts A
  obtain ⟨F⟩ := period_connected_coord (E := W) H.hf H.ho H.hs H.ht H.os H.ot H.change i₀
    (period_chain P.op P.conn P.cover e es et hc i₀)
  let a := (Subalgebra.equivOfEq _ _ (P.fibre_eq W i₀ i₀ (P.mem i₀))).symm.toLinearEquiv
  let b := a.trans (Charts.frame F i₀).symm
  exact FrameCover.exists_of_charts H P.cover (fun i ↦ b.trans (F i)) he es et m

end Patches

/-- Actual identity groupoid on an arbitrary space. -/
def units (X : Type) [TopologicalSpace X] : Composition (@id X) id where
  mul p := p.val.1
  cont := continuous_subtype_val.fst
  src _ := rfl
  tgt p := p.property

/-- In the absence of additional arrows, this needs just local solvability on a
connected open set and a chosen point. -/
def framesOfSol [CompleteSpace E] [CompleteSpace V] [Countable G]
    (ho : IsOpen S) (hc : IsPreconnected S) (hs : ∀ x ∈ S, ∃ F, M.Sol F x) (i₀ : S) :
    let P := Patches.ofSol ho hs
    FrameCover G W (P.Space W i₀) P.U P.f id id id (units S) := by
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc
  exact Classical.choice ((Patches.ofSol ho hs).exists_frames W (.identity M ho) continuous_id
    (fun _ ↦ rfl) (fun _ ↦ rfl) (units S) (fun _ h _ hn ↦ h.eq_univ hn) i₀)

end Solutions

/-! ## The associated real local system and its arrow isomorphisms -/

namespace FrameCover
variable {W N R : Type} [AddCommGroup W] [Module ℝ W] [DistribMulAction G W]
  [SMulCommClass G ℝ W] [AddCommGroup N] [Module ℝ N] [TopologicalSpace R]
  {s t : R → S} {e : S → R} {m : Composition s t} {P : Patches M S}
  (C : FrameCover G W N P.U P.f s t e m)

/-- Read a frame as a basis isomorphism into the *germ* algebra. -/
def atGerm (i x : S) (hx : x ∈ P.U i) (z : C.Z.TotalSpace) :
    N ≃ₗ[ℝ] centralizer W (P.point i x hx) :=
  (Charts.readFrame C.F C.Z i z).trans (Subalgebra.equivOfEq _ _ (P.fibre_eq W i x hx)).toLinearEquiv

theorem atGerm_val (i x : S) (hx : x ∈ P.U i) (z : C.Z.TotalSpace) (v : N) :
    (C.atGerm i x hx z v).val = (Charts.readFrame C.F C.Z i z v).val := rfl

/-- The two readings of a single frame agree under the canonical change of germ. -/
theorem overlap [CompleteSpace E] [CompleteSpace V] [Countable G]
    (i j x : S) (hi : x ∈ P.U i) (hj : x ∈ P.U j) (z : C.Z.TotalSpace)
    (hz : C.Z.proj z = x) (v : N) :
    compareGerms W (p := P.point i x hi) (q := P.point j x hj) rfl (C.atGerm i x hi z v) =
      C.atGerm j x hj z v := by
  obtain ⟨g, hg⟩ := C.charts.change i j (e x) (by rwa [C.es]) (by rwa [C.et])
  have he : g • P.point i x hi = P.point j x hj := by
    apply (M.smul_branch_eq _ _ _).mpr
    rw [← P.baseOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x, EventuallyEq, eventually_map]
    filter_upwards [C.he.continuousAt.eventually hg] with y hy
    rw [C.es, C.et] at hy
    exact hy
  apply Subtype.ext
  refine (compareGerms_apply W (p := P.point i x hi) (q := P.point j x hj) rfl he
    (C.atGerm i x hi z v)).trans ?_
  have h := C.read_conjugate i j (e x) (by rwa [C.es]) (by rwa [C.et]) z
    ((C.es x).trans hz.symm) hg v
  have hu : C.act (e x) z = z := by rw [← hz]; exact C.laws.unit z
  rw [hu] at h
  exact h.symm

/-- The preferred germ at `x` is the centre of its own patch. -/
abbrev read (x : S) (z : C.Z.TotalSpace) : N ≃ₗ[ℝ] P.Space W x := C.atGerm x x (P.mem x) z

theorem read_translate (x : S) (z : C.Z.TotalSpace) (d : N ≃ₗ[ℝ] N) (v : N) :
    C.read x (retDeck C.Z d z) v = C.read x z (d⁻¹ v) := by
  apply Subtype.ext
  have h := congrArg Subtype.val (C.read_deck x z d v)
  exact h

abbrev Above (x : S) := ↥(C.Z.proj ⁻¹' {x})

def initial (x : S) : C.Above x := ⟨(C.surj x).choose, (C.surj x).choose_spec⟩

/-- The covering fibre consists of exactly the linear frames of the intrinsic
centralizer. The forward map just reads the given frame. -/
def framesAt (x : S) : C.Above x ≃ (N ≃ₗ[ℝ] P.Space W x) := by
  refine Equiv.ofBijective (fun z ↦ C.read x z.val) ⟨?_, ?_⟩
  · intro z z' h
    change C.read x z.val = C.read x z'.val at h
    obtain ⟨d, hd⟩ := C.deck.fibre z.val z'.val (z.property.trans z'.property.symm)
    have he : d⁻¹ = 1 := by
      apply LinearEquiv.ext
      intro v
      apply (C.read x z.val).injective
      rw [← C.read_translate, hd, h]
      rfl
    apply Subtype.ext
    rw [inv_eq_one.mp he, C.deck.one] at hd
    exact hd
  · intro f
    let z := C.initial x
    let d := f.trans (C.read x z.val).symm
    refine ⟨⟨retDeck C.Z d⁻¹ z.val, (C.deck.proj d⁻¹ z.val).trans z.property⟩, ?_⟩
    change C.read x (retDeck C.Z d⁻¹ z.val) = f
    apply LinearEquiv.ext
    intro v
    rw [C.read_translate, inv_inv]
    exact (C.read x z.val).apply_symm_apply (f v)

@[simp] theorem framesAt_apply (x : S) (z : C.Above x) :
    C.framesAt x z = C.read x z.val := rfl

/-- Deck-commutation of actual path lifting. -/
theorem monodromy_deck {x y : S} (γ : Path.Homotopic.Quotient x y) (z z' : C.Above x)
    (d : N ≃ₗ[ℝ] N) (hd : retDeck C.Z d z.val = z'.val) :
    retDeck C.Z d (C.covering.monodromy γ z).val = (C.covering.monodromy γ z').val := by
  obtain ⟨γ⟩ := γ
  let l := C.covering.liftPath γ.toContinuousMap z.val (γ.source.trans z.property.symm)
  have hl : (⟨retDeck C.Z d, C.deck.cont d⟩ : C(C.Z.TotalSpace, C.Z.TotalSpace)).comp l =
      C.covering.liftPath γ.toContinuousMap z'.val (γ.source.trans z'.property.symm) := by
    apply (C.covering.eq_liftPath_iff' _).mpr
    constructor
    · funext u
      exact (C.deck.proj d (l u)).trans (congrFun (C.covering.liftPath_lifts _ _ _) u)
    · exact (congrArg (retDeck C.Z d) (C.covering.liftPath_zero _ _ _)).trans hd
  exact DFunLike.congr_fun hl 1

/-- Transport on real endomorphisms obtained by lifting a homotopy class of paths. -/
def parallel {x y : S} (γ : Path.Homotopic.Quotient x y) : P.Space W x ≃ₗ[ℝ] P.Space W y :=
  (C.read x (C.initial x).val).symm.trans
    (C.read y (C.covering.monodromy γ (C.initial x)).val)

/-- The formula works with every initial frame. In particular, the arbitrary section
used to write down `parallel` does not have to be continuous. -/
theorem parallel_apply {x y : S} (γ : Path.Homotopic.Quotient x y) (z : C.Above x) (v : N) :
    C.parallel γ (C.read x z.val v) = C.read y (C.covering.monodromy γ z).val v := by
  obtain ⟨d, hd⟩ := C.deck.fibre (C.initial x).val z.val
    ((C.initial x).property.trans z.property.symm)
  rw [← C.monodromy_deck γ _ _ d hd, ← hd, C.read_translate, C.read_translate]
  unfold parallel
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem parallel_id (x : S) : C.parallel (.refl x) = LinearEquiv.refl ℝ _ := by
  apply LinearEquiv.ext
  intro u
  obtain ⟨v, rfl⟩ := (C.read x (C.initial x).val).surjective u
  rw [C.parallel_apply, C.covering.monodromy_refl]
  rfl

theorem parallel_comp {x y z : S} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) :
    C.parallel (γ.trans δ) = (C.parallel γ).trans (C.parallel δ) := by
  apply LinearEquiv.ext
  intro u
  obtain ⟨v, rfl⟩ := (C.read x (C.initial x).val).surjective u
  rw [LinearEquiv.trans_apply, C.parallel_apply, C.parallel_apply, C.parallel_apply,
    C.covering.monodromy_trans_apply]

/-- A real local system, with fibres the centralizers themselves. -/
def realLocalSystem : CategoryTheory.Functor (FundamentalGroupoid S) (ModuleCat ℝ) where
  obj x := ModuleCat.of ℝ (P.Space W x.as)
  map γ := ModuleCat.ofHom (C.parallel γ).toLinearMap
  map_id x := by
    change ModuleCat.ofHom (C.parallel (.refl x.as)).toLinearMap = _
    rw [C.parallel_id]
    rfl
  map_comp γ δ := by
    change ModuleCat.ofHom (C.parallel (Path.Homotopic.Quotient.trans γ δ)).toLinearMap = _
    rw [C.parallel_comp]
    rfl

/-- Arrow transport is an algebra equivalence, specified also for equal endpoints
written differently. This avoids any implicit identifications in the composition law. -/
def move (r : R) (x y : S) (hx : s r = x) (hy : t r = y) :
    P.Space W x ≃ₐ[ℝ] P.Space W y :=
  ((Subalgebra.equivOfEq _ _ (P.fibre_eq W x x (P.mem x))).symm.trans
    ((C.charts.span x y).transport ℝ W ⟨r, by rw [mem_preimage, hx]; exact P.mem x,
      by rw [mem_preimage, hy]; exact P.mem y⟩)).trans
      (Subalgebra.equivOfEq _ _ (P.fibre_eq W y y (P.mem y)))

theorem move_apply (r : R) (x y : S) (hx : s r = x) (hy : t r = y)
    (z : C.Z.TotalSpace) (hz : C.Z.proj z = x) (v : N) :
    C.move r x y hx hy (C.read x z v) = C.read y (C.act r z) v := by
  subst x y
  have h := congrArg Subtype.val (C.in_chart _ _ r (P.mem _) (P.mem _) z hz.symm v)
  exact Subtype.ext h

theorem move_unit (x : S) : C.move (e x) x x (C.es x) (C.et x) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro u
  obtain ⟨z, hz⟩ := C.surj x
  obtain ⟨v, rfl⟩ := (C.read x z).surjective u
  have he : C.act (e x) z = z := by rw [← hz]; exact C.laws.unit _
  rw [C.move_apply _ _ _ _ _ z hz, he]
  rfl

/-- The intrinsic transports respect the specified multiplication of arrows. -/
theorem move_comp (p : Pairs s t) :
    (C.move p.val.1 (s p.val.1) (t p.val.1) rfl rfl).trans
      (C.move p.val.2 (t p.val.1) (t p.val.2) p.property.symm rfl) =
    C.move (m.mul p) (s p.val.1) (t p.val.2) (m.src p) (m.tgt p) := by
  apply AlgEquiv.ext
  intro u
  obtain ⟨z, hz⟩ := C.surj (s p.val.1)
  obtain ⟨v, rfl⟩ := (C.read _ z).surjective u
  have h : C.act p.val.2 (C.act p.val.1 z) = C.act (m.mul p) z := C.laws.comp p z hz.symm
  have ht : C.Z.proj (C.act p.val.1 z) = t p.val.1 := C.laws.target _ _ hz.symm
  rw [AlgEquiv.trans_apply, C.move_apply _ _ _ _ _ z hz,
    C.move_apply _ _ _ _ _ _ ht, h, C.move_apply _ _ _ _ _ z hz]

/-- Moving an arrow along a path commutes with lifting its two endpoint paths. -/
theorem monodromy_act {r u : R} (p : Path r u) (z : C.Above (s r)) :
    C.act u (C.covering.monodromy (.mk (p.map C.charts.hs)) z).val =
      (C.covering.monodromy (.mk (p.map C.charts.ht))
        ⟨C.act r z.val, C.laws.target _ _ z.property.symm⟩).val := by
  let l := C.covering.liftPath (p.map C.charts.hs).toContinuousMap z.val
    ((p.map C.charts.hs).source.trans z.property.symm)
  have hl (i : unitInterval) : s (p i) = C.Z.proj (l i) :=
    (congrFun (C.covering.liftPath_lifts (p.map C.charts.hs).toContinuousMap z.val
      ((p.map C.charts.hs).source.trans z.property.symm)) i).symm
  let k : C(unitInterval, C.Z.TotalSpace) := ⟨fun i ↦ C.act (p i) (l i),
    C.laws.continuous.comp ((p.continuous.prodMk l.continuous).subtype_mk hl)⟩
  have hk : k = C.covering.liftPath (p.map C.charts.ht).toContinuousMap (C.act r z.val)
      ((p.map C.charts.ht).source.trans (C.laws.target r z.val z.property.symm).symm) := by
    apply (C.covering.eq_liftPath_iff' _).mpr
    refine ⟨funext fun i ↦ C.laws.target _ _ (hl i), ?_⟩
    exact congrArg₂ C.act p.source (C.covering.liftPath_zero _ _ _)
  exact (congrArg (fun a ↦ C.act a (l 1)) p.target.symm).trans (DFunLike.congr_fun hk 1)

/-- Naturality on the arrow space of the local system of real vector spaces. -/
theorem move_natural {r u : R} (p : Path r u) (w : P.Space W (s r)) :
    C.move u (s u) (t u) rfl rfl (C.parallel (.mk (p.map C.charts.hs)) w) =
      C.parallel (.mk (p.map C.charts.ht)) (C.move r (s r) (t r) rfl rfl w) := by
  let z := C.initial (s r)
  let z' : C.Above (t r) := ⟨C.act r z.val, C.laws.target _ _ z.property.symm⟩
  obtain ⟨v, rfl⟩ := (C.read _ z.val).surjective w
  rw [C.parallel_apply, C.move_apply _ _ _ _ _ _
    (C.covering.monodromy (.mk (p.map C.charts.hs)) z).property,
    C.monodromy_act, C.move_apply _ _ _ _ _ _ z.property]
  exact (C.parallel_apply _ z' v).symm

section Charts
variable [CompleteSpace E] [CompleteSpace V] [Countable G]

/-- The reference germ and any local lift are canonically identified over their base
point. This map uses no choice of frames. -/
def _root_.Q478.Twelve.PeriodFrames.Patches.toChart (W : Type) [AddCommGroup W] [Module ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] (P : Patches M S) (i x : S) (hi : x ∈ P.U i) :
    P.Space W x ≃ₐ[ℝ] fibre ℝ W G ((P.U i).domRestrict (P.f i)) :=
  (compareGerms W (p := P.point x x (P.mem x)) (q := P.point i x hi) rfl).trans
    (Subalgebra.equivOfEq _ _ (P.fibre_eq W i x hi)).symm

theorem read_chart (i x : S) (hi : x ∈ P.U i) (z : C.Z.TotalSpace)
    (hz : C.Z.proj z = x) (v : N) :
    P.toChart W i x hi (C.read x z v) = Charts.readFrame C.F C.Z i z v := by
  have h := C.overlap x i x (P.mem x) hi z hz v
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- On a path lying in one chart the local system is constant in the actual
centralizer algebra of that chart. This characterizes the path map in local coordinates. -/
theorem parallel_chart (i : S) {x y : S} (hx : x ∈ P.U i) (hy : y ∈ P.U i)
    (p : Path x y) (hp : ∀ a, p a ∈ P.U i) (w : P.Space W x) :
    P.toChart W i y hy (C.parallel (.mk p) w) = P.toChart W i x hx w := by
  let z := C.initial x
  obtain ⟨v, rfl⟩ := (C.read x z.val).surjective w
  rw [C.parallel_apply, C.read_chart _ _ _ _ (C.covering.monodromy (.mk p) z).property,
    C.read_chart _ _ _ _ z.property]
  let l := C.covering.liftPath p.toContinuousMap z.val (p.source.trans z.property.symm)
  have hl : ∀ a, l a ∈ (C.Z.localTriv i).source := by
    intro a
    rw [Bundle.Trivialization.mem_source]
    change C.Z.proj (l a) ∈ C.Z.baseSet i
    have he : C.Z.proj (l a) = p a := congrFun
      (C.covering.liftPath_lifts p.toContinuousMap z.val (p.source.trans z.property.symm)) a
    rw [C.base, he]
    exact hp a
  have hc : Continuous (fun a ↦ (C.Z.localTriv i (l a)).2) :=
    ((C.Z.localTriv i).continuousOn.comp_continuous l.continuous hl).snd
  have h := ((IsLocallyConstant.iff_continuous _).mpr hc).apply_eq_of_preconnectedSpace 1 0
  have h0 : l 0 = z.val := C.covering.liftPath_zero _ _ _
  change (C.Z.localTriv i (l 1)).2 = (C.Z.localTriv i (l 0)).2 at h
  rw [h0] at h
  exact congrArg (fun a : N ≃ₗ[ℝ] N ↦ Charts.frame C.F i (a v)) h

/-- Every arrow acts by the conjugation formula of Lemma 4.1, in every chart and for
*any* group element giving equality of germs along the arrow. -/
theorem move_chart (i j : S) (r : R) (hi : s r ∈ P.U i) (hj : t r ∈ P.U j)
    {g : G} (hg : ∀ᶠ a in 𝓝 r, g • P.f i (s a) = P.f j (t a)) (w : P.Space W (s r)) :
    (P.toChart W j (t r) hj (C.move r (s r) (t r) rfl rfl w)).val =
      conjugateLinear g (P.toChart W i (s r) hi w).val := by
  obtain ⟨z, hz⟩ := C.surj (s r)
  obtain ⟨v, rfl⟩ := (C.read (s r) z).surjective w
  have ht : C.Z.proj (C.act r z) = t r := C.laws.target _ _ hz.symm
  rw [C.move_apply _ _ _ _ _ z hz, C.read_chart _ _ _ _ ht, C.read_chart _ _ _ _ hz]
  exact C.read_conjugate i j r hi hj z hz.symm hg v

/-- Compare the reference stalk to the algebra of any solution germ at `x`. -/
def _root_.Q478.Twelve.PeriodFrames.Patches.inGerm (W : Type) [AddCommGroup W] [Module ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] (P : Patches M S) (x : S) (p : M.Point)
    (hp : x.val = M.proj p) : P.Space W x ≃ₐ[ℝ] centralizer W p :=
  compareGerms W (p := P.point x x (P.mem x)) (q := p) hp

/-- Reading a parallel frame in any germ uses precisely its change of marking. -/
theorem read_inGerm (i x : S) (hi : x ∈ P.U i) (z : C.Z.TotalSpace) (hz : C.Z.proj z = x)
    (p : M.Point) (hp : x.val = M.proj p) {g : G} (hg : g • P.point i x hi = p) (v : N) :
    (P.inGerm W x p hp (C.read x z v)).val =
      conjugateLinear g (Charts.readFrame C.F C.Z i z v).val := by
  have hc := compareGerms_comp W (p := P.point x x (P.mem x)) (q := P.point i x hi)
    (r := p) rfl hp
  have he := DFunLike.congr_fun hc (C.read x z v)
  rw [AlgEquiv.trans_apply] at he
  have h := C.overlap x i x (P.mem x) hi z hz v
  unfold read at he
  rw [h] at he
  have he' := congrArg Subtype.val he.symm
  exact he'.trans (compareGerms_apply W (p := P.point i x hi) (q := p) hp hg _)

/-- On the pullback to the period-germ cover the local system is a locally constant
subsystem of the constant space of endomorphisms. Here `l` is a family of frames and
`k` a family of germs over the same map, with arbitrary parameter space. -/
theorem locally_constant_eval {T : Type} [TopologicalSpace T]
    (l : T → C.Z.TotalSpace) (k : T → M.Point) (hl : Continuous l) (hk : Continuous k)
    (h : ∀ a, (C.Z.proj (l a)).val = M.proj (k a)) (v : N) :
    IsLocallyConstant (fun a ↦ (P.inGerm W _ (k a) (h a) (C.read _ (l a) v)).val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  let i := C.Z.proj (l a)
  have hi : i ∈ P.U i := P.mem i
  obtain ⟨g, hg⟩ := (M.proj_eq_iff (k a) (P.point i i hi)).mp (h a).symm
  change g • P.point i i hi = k a at hg
  let L := fun b ↦ g • P.F i b
  have hka : k a ∈ M.sheet univ L := by rw [← hg]; exact ⟨mem_univ _, rfl⟩
  have hla : l a ∈ (C.Z.localTriv i).source := by
    rw [Bundle.Trivialization.mem_source]
    change C.Z.proj (l a) ∈ C.Z.baseSet i
    rw [C.base]
    exact hi
  have hc : ContinuousAt (fun b ↦ (C.Z.localTriv i (l b)).2) a :=
    (((C.Z.localTriv i).continuousAt hla).comp hl.continuousAt).snd
  have hv : ∀ᶠ b in 𝓝 a, (C.Z.localTriv i (l b)).2 = (C.Z.localTriv i (l a)).2 :=
    hc.eventually ((isOpen_discrete _).eventually_mem (mem_singleton _))
  filter_upwards [hk.continuousAt.eventually ((M.sheet_open isOpen_univ L).eventually_mem hka),
    (C.covering.continuous.comp hl).continuousAt.eventually ((P.op i).eventually_mem hi), hv]
    with b hb hb' he
  have hg' : g • P.point i (C.Z.proj (l b)) hb' = k b :=
    M.sheet_inj univ L ⟨mem_univ _, rfl⟩ hb (h b)
  refine (C.read_inGerm i _ hb' (l b) rfl _ (h b) hg' v).trans ?_
  refine Eq.trans ?_ (C.read_inGerm i _ hi (l a) rfl _ (h a) hg v).symm
  unfold Charts.readFrame
  rw [he]

/-- A lifted path of actual analytic germs trivializes transport inside `End ℝ W`.
The equality is independent of the initial germ chosen over the source. -/
theorem parallel_germs {x y : S} (p : Path x y) (k : unitInterval → M.Point)
    (hk : Continuous k) (h : ∀ a, (p a).val = M.proj (k a)) (w : P.Space W x) :
    (P.inGerm W y (k 1) ((congrArg Subtype.val p.target.symm).trans (h 1))
      (C.parallel (.mk p) w)).val =
    (P.inGerm W x (k 0) ((congrArg Subtype.val p.source.symm).trans (h 0)) w).val := by
  let z := C.initial x
  obtain ⟨v, rfl⟩ := (C.read x z.val).surjective w
  rw [C.parallel_apply]
  let l := C.covering.liftPath p.toContinuousMap z.val (p.source.trans z.property.symm)
  have hl (a) : C.Z.proj (l a) = p a := congrFun
    (C.covering.liftPath_lifts p.toContinuousMap z.val (p.source.trans z.property.symm)) a
  have hm (a) := (congrArg Subtype.val (hl a)).trans (h a)
  have H := (C.locally_constant_eval l k l.continuous hk hm v).apply_eq_of_preconnectedSpace 1 0
  have indep (i j : S) (p' : M.Point) (hi : i.val = M.proj p') (hj : j.val = M.proj p')
      (b : C.Z.TotalSpace) :
      (P.inGerm W i p' hi (C.read i b v)).val =
      (P.inGerm W j p' hj (C.read j b v)).val := by
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    rfl
  have aux (a : unitInterval) (b : S) (hb : p a = b) (z' : C.Z.TotalSpace) (hz : l a = z') :
      (P.inGerm W _ (k a) (hm a) (C.read _ (l a) v)).val =
      (P.inGerm W b (k a) ((congrArg Subtype.val hb.symm).trans (h a)) (C.read b z' v)).val := by
    subst z'
    exact indep _ _ _ _ _ _
  exact (aux 1 _ p.target _ rfl).symm.trans (H.trans
    (aux 0 _ p.source _ (C.covering.liftPath_zero _ _ _)))

/-! ## Independence of the entire system of patches and of all chosen frames -/

variable {N' : Type} [AddCommGroup N'] [Module ℝ N'] {Q : Patches M S}
  (D : FrameCover G W N' Q.U Q.f s t e m)

/-- The comparison between two choices of patches is intrinsic at each point. -/
def _root_.Q478.Twelve.PeriodFrames.Patches.compare (W : Type) [AddCommGroup W] [Module ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] (P Q : Patches M S) (x : S) :
    P.Space W x ≃ₐ[ℝ] Q.Space W x := P.inGerm W x (Q.point x x (Q.mem x)) rfl

theorem _root_.Q478.Twelve.PeriodFrames.Patches.inGerm_compare (P Q : Patches M S)
    (x : S) (p : M.Point) (h : x.val = M.proj p) (u : P.Space W x) :
    Q.inGerm W x p h (P.compare W Q x u) = P.inGerm W x p h u :=
  DFunLike.congr_fun (compareGerms_comp W (p := P.point x x (P.mem x))
    (q := Q.point x x (Q.mem x)) (r := p) rfl h) u

/-- The common germ lift used to compare two systems exists by `PeriodLocal.covering`. -/
theorem _root_.Q478.Twelve.PeriodFrames.Patches.lift_germs (P : Patches M S)
    {x y : S} (p : Path x y) :
    ∃ k : unitInterval → M.Point, Continuous k ∧ ∀ a, (p a).val = M.proj (k a) := by
  have hs : ∀ x ∈ S, ∃ F, M.Sol F x := fun x hx ↦
    ⟨P.F ⟨x, hx⟩, P.sol _ _ (P.mem ⟨x, hx⟩)⟩
  obtain ⟨hc, hf⟩ := M.covering hs
  obtain ⟨u, hu⟩ := hf x
  let k := hc.liftPath p.toContinuousMap u (p.source.trans hu.symm)
  refine ⟨fun a ↦ (k a).val, continuous_subtype_val.comp k.continuous, fun a ↦ ?_⟩
  have ha : M.projection S (k a) = p a := congrFun (hc.liftPath_lifts _ _ _) a
  exact congrArg Subtype.val ha.symm

/-- Every change of patches and frames intertwines all homotopy transports. -/
theorem compare_parallel {x y : S} (γ : Path.Homotopic.Quotient x y) (w : P.Space W x) :
    P.compare W Q y (C.parallel γ w) = D.parallel γ (P.compare W Q x w) := by
  obtain ⟨p⟩ := γ
  change P.compare W Q y (C.parallel (.mk p) w) = D.parallel (.mk p) (P.compare W Q x w)
  obtain ⟨k, hk, h⟩ := P.lift_germs p
  apply (Q.inGerm W y (k 1) ((congrArg Subtype.val p.target.symm).trans (h 1))).injective
  apply Subtype.ext
  rw [Patches.inGerm_compare, C.parallel_germs p k hk h, D.parallel_germs p k hk h,
    Patches.inGerm_compare]

/-- Canonical natural isomorphism of the resulting real local systems. -/
def localSystemIso : CategoryTheory.Iso C.realLocalSystem D.realLocalSystem :=
  CategoryTheory.NatIso.ofComponents (fun x ↦ (P.compare W Q x.as).toLinearEquiv.toModuleIso)
    (by
      intro x y γ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact C.compare_parallel D (x := x.as) (y := y.as) γ w)

omit [CompleteSpace E] [CompleteSpace V] [Countable G] in
/-- Formula in the two reference germs of the system. -/
theorem move_conjugate (r : R) {g : G}
    (hg : ∀ᶠ a in 𝓝 r, g • P.f (s r) (s a) = P.f (t r) (t a)) (w : P.Space W (s r)) :
    (C.move r (s r) (t r) rfl rfl w).val = conjugateLinear g w.val := by
  obtain ⟨z, hz⟩ := C.surj (s r)
  obtain ⟨v, rfl⟩ := (C.read (s r) z).surjective w
  rw [C.move_apply _ _ _ _ _ z hz]
  exact C.read_conjugate _ _ r (P.mem _) (P.mem _) z hz.symm hg v

/-- The same comparison also intertwines descent along *all* arrows, including inertia. -/
theorem compare_move (r : R) (w : P.Space W (s r)) :
    P.compare W Q (t r) (C.move r (s r) (t r) rfl rfl w) =
    D.move r (s r) (t r) rfl rfl (P.compare W Q (s r) w) := by
  obtain ⟨a, ha⟩ := M.change_germ (P.sol _ _ (P.mem (s r))) (Q.sol _ _ (Q.mem (s r)))
  obtain ⟨b, hb⟩ := M.change_germ (P.sol _ _ (P.mem (t r))) (Q.sol _ _ (Q.mem (t r)))
  obtain ⟨g, hg⟩ := C.charts.change (s r) (t r) r (P.mem _) (P.mem _)
  have hk : ∀ᶠ u in 𝓝 r, (b * g * a⁻¹) • Q.f (s r) (s u) = Q.f (t r) (t u) := by
    filter_upwards [hg, (continuous_subtype_val.comp C.charts.hs).continuousAt.eventually ha,
      (continuous_subtype_val.comp C.charts.ht).continuousAt.eventually hb] with u hu h₁ h₂
    change a • P.f (s r) (s u) = Q.f (s r) (s u) at h₁
    change b • P.f (t r) (t u) = Q.f (t r) (t u) at h₂
    rw [← h₁, mul_smul, inv_smul_smul, mul_smul, hu, h₂]
  have hc (x : S) (d : G) (hd : (fun y ↦ d • P.F x y) =ᶠ[𝓝 x.val] Q.F x)
      (v : P.Space W x) : (P.compare W Q x v).val = conjugateLinear d v.val :=
    compareGerms_apply W (p := P.point x x (P.mem x)) (q := Q.point x x (Q.mem x)) rfl
      ((M.smul_branch_eq _ _ _).mpr hd) v
  apply Subtype.ext
  rw [hc _ b hb, C.move_conjugate r hg, D.move_conjugate r hk, hc _ a ha]
  apply LinearMap.ext
  intro v
  change b • g • w.val (g⁻¹ • b⁻¹ • v) =
    (b * g * a⁻¹) • a • w.val (a⁻¹ • (b * g * a⁻¹)⁻¹ • v)
  simp only [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]

end Charts
end FrameCover

/-! ## Full polarized weight-one flags, over the entire Legendre product -/

open LegendreProduct LegendreProduct.PolarizedOrbit

/-- A real frame covering for the integral symplectic action, using the actual
representation on the sum of `n` real planes. -/
def flagFrames {n : ℕ} [CompleteSpace E] {f : E → PeriodTarget n}
    (ho : IsOpen S) (hc : IsPreconnected S) (ha : FlagAtlas S f) (i₀ : S) :=
  framesOfSol (RealSpace n) ho hc (flags_solvable ho ha) i₀

theorem parameterDomain_preconnected (n : ℕ) : IsPreconnected (parameterDomain n) := by
  let D : Set ℂ := {0, 1}ᶜ
  have hd : IsConnected D := (show ({0, 1} : Set ℂ).Countable by simp).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  let _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp hd
  let f : (Fin n → D) → (Fin n → ℂ) := fun a i ↦ (a i).val
  have hf : Continuous f := continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  have he : parameterDomain n = range f := by
    have hi (z : ℂ) : z ∈ D ↔ Valid z := by simp [LegendreProduct.Valid, D]
    ext x
    constructor
    · intro h
      exact ⟨fun i ↦ ⟨x i, (hi _).mpr (h i)⟩, rfl⟩
    · rintro ⟨a, rfl⟩ i
      exact (hi _).mp (a i).property
  rw [he]
  exact isPreconnected_range hf

/-- There are no remaining atlas, frame, connectedness or freeness inputs in this example. -/
def productFrames (n : ℕ) :=
  flagFrames (product_comparison n).1 (parameterDomain_preconnected n)
    (product_comparison n).2.2.1.toFlagAtlas ⟨fun _ ↦ 2, fun _ ↦ by norm_num [LegendreProduct.Valid]⟩

/-- The real local system on `(ℂ ∖ {0,1})ⁿ` obtained using the full integral symplectic group. -/
def productLocalSystem (n : ℕ) :
    CategoryTheory.Functor (FundamentalGroupoid (parameterDomain n)) (ModuleCat ℝ) :=
  (productFrames n).realLocalSystem

end Q478.Twelve.PeriodFrames
