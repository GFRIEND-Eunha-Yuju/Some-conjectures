import OriginalDescent
import PeriodFrames
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# §4.2. Inertia of the centralizer system on an étale coarse window

An arrow above a window point with equal endpoints has equal source and target
as germs. The identity change of lift therefore computes its matrix on the
centralizer. This gives descent for the actual principal covering of frames.
-/

noncomputable section
open Set Filter Topology Q478.Hodge
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Twelve.PeriodFrames
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

namespace Positive.PathGeneration.Window
variable {X R U V : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] {s t : R → X} (W : Window s t U V)

/-- Restrict both endpoints to the image of the *same* local sheet of `W.base`.
No choice of a local inverse to the source or target map is needed. -/
theorem identity_germ (ho : IsOpenMap W.obj) (hs : Continuous s) (ht : Continuous t)
    (hc : W.RespectsArrows) (u : U) (r : R) (hr : s r = W.obj u) (hr' : t r = W.obj u) :
    s =ᶠ[𝓝 r] t := by
  obtain ⟨B,hB,hu,inj⟩ := W.etale.isLocallyInjective u
  have H := ho _ hB
  have h₁ : ∀ᶠ a in 𝓝 r, s a ∈ W.obj '' B := (H.preimage hs).mem_nhds ⟨u,hu,hr.symm⟩
  have h₂ : ∀ᶠ a in 𝓝 r, t a ∈ W.obj '' B := (H.preimage ht).mem_nhds ⟨u,hu,hr'.symm⟩
  filter_upwards [h₁,h₂] with a ha hb
  obtain ⟨w,hw,es⟩ := ha
  obtain ⟨z,hz,et⟩ := hb
  exact es.symm.trans ((congrArg W.obj (inj hw hz (hc w z a es.symm et.symm))).trans et)

/-- On a double overlap the two arrows can be compared by composing with
any arrow in the reverse direction. No groupoid inverse law is required. -/
theorem TrivialInertia.same_endpoints {W : Window s t U V} {E : Type} [TopologicalSpace E]
    {e : X → R} {m : Composition s t} {f : E → X} {L : R → E → E}
    (hi : W.TrivialInertia f L) (h : ActionLaws s t e m f L)
    {u v : U} (hb : W.base u = W.base v) {r a : R}
    (hrs : s r = W.obj u) (hrt : t r = W.obj v) (has : s a = W.obj u) (hat : t a = W.obj v)
    {z : E} (hz : f z = W.obj u) : L r z = L a z := by
  obtain ⟨b,hbs,hbt⟩ := W.overlap v u hb.symm
  let p : Pairs s t := ⟨(r,b),hrt.trans hbs.symm⟩
  let q : Pairs s t := ⟨(b,a),hbt.trans has.symm⟩
  have h₁ : L b (L r z) = z := (h.comp p z (hrs.trans hz.symm)).trans
    (hi u _ ((m.src p).trans hrs) ((m.tgt p).trans hbt) z hz)
  have ht := (h.target r z (hrs.trans hz.symm)).trans hrt
  have h₂ : L a (L b (L r z)) = L r z := (h.comp q _ (hbs.trans ht.symm)).trans
    (hi v _ ((m.src q).trans hbs) ((m.tgt q).trans hat) _ ht)
  exact h₂.symm.trans (congrArg (L a) h₁)

end Positive.PathGeneration.Window

section Charts
variable {X R I G D E M U V : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [Group G] [MulAction G D]
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M] {O : I → Set X} {f : I → X → D} {s t : R → X}
    {e : X → R} {m : Composition s t}

namespace Positive.TransportAdapter.Charts
variable (A : Charts G O f s t) (F : PeriodCoord G E M O f)

/-- Intrinsic version before a common centralizer vector space is chosen. -/
theorem transport_of_identity_germ (E : Type) [AddCommGroup E] [Module ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] (i : I)
    (r : ↥(s ⁻¹' O i ∩ t ⁻¹' O i)) (h : s =ᶠ[𝓝 r.val] t) :
    (A.span i i).transport ℝ E r = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  have hg : ∀ᶠ y in 𝓝 r.val, (1 : G) • f i (s y) = f i (t y) := by
    filter_upwards [h] with y hy
    rw [one_smul,hy]
  refine ((A.span i i).transport_apply ℝ E (r := r) (g := 1)
    (continuous_subtype_val.continuousAt.eventually hg) u).trans ?_
  apply LinearMap.ext
  intro v
  change conjugateMap (1 : G) u.val v = u.val v
  simp [conjugateMap]

include A in
/-- A germ fixing the source chart may have a nonidentity lift. Its action on
that chart's centralizer agrees with the one computed using the identity lift. -/
theorem matrix_of_identity_germ {i : I} {r : R} (hi : s r ∈ O i)
    {c : M ≃ₗ[ℝ] M} (hg : periodGerm F i i s t r c) (h : s =ᶠ[𝓝 r] t) : c = 1 := by
  refine period_germ_unique F (A.hf i) A.os hi (A.ho i) hg ⟨1,?_,change_one F⟩
  filter_upwards [h] with a ha
  rw [one_smul,ha]

variable {c : I → I → R → M ≃ₗ[ℝ] M}
    (hg : ∀ i j r, s r ∈ O i → t r ∈ O j → periodGerm F i j s t r (c i j r))
    [TopologicalSpace (M ≃ₗ[ℝ] M)] (Z : FiberBundleCore I X (M ≃ₗ[ℝ] M))
    (hZ : Z.baseSet = O)
include A hg hZ

/-- Pointwise identity on all frames over the source, for any such germ. -/
theorem arrow_of_identity_germ (r : R) (h : s =ᶠ[𝓝 r] t) (z : Z.TotalSpace)
    (hz : s r = Z.proj z) : retBundleArrow Z s t c r z = z := by
  have he : s r = t r := h.self_of_nhds
  refine ret_bundle_arrow_id Z s t c r he ?_ z hz
  intro i hi
  rw [hZ] at hi
  exact A.matrix_of_identity_germ F hi (hg i i r hi (he ▸ hi)) h

/-- The geometric assumptions on the window suffice for trivial inertia. -/
theorem trivialInertia (W : Window s t U V) (ho : IsOpenMap W.obj) (hc : W.RespectsArrows) :
    W.TrivialInertia Z.proj (retBundleArrow Z s t c) := by
  intro u r hs ht z hz
  exact A.arrow_of_identity_germ F hg Z hZ r (W.identity_germ ho A.hs A.ht hc u r hs ht)
    z (hs.trans hz.symm)

/-- Descent of a centralizer frame model built with any choices of germs. -/
theorem originalDescent (W : Window s t U V) (ho : IsOpenMap W.obj) (hc : W.RespectsArrows)
    (hf : IsCoveringMap Z.proj) (h : ActionLaws s t e m Z.proj (retBundleArrow Z s t c)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison Z.proj (retBundleArrow Z s t c) v) :=
  W.originalDescent_of_open hf h ho A.os A.ht hc (A.trivialInertia F hg Z hZ W ho hc)

end Positive.TransportAdapter.Charts

namespace Q478.Twelve.PeriodFrames.FrameCover
attribute [local instance] discreteGL discreteGL_spec
variable (C : FrameCover G E M O f s t e m) (W : Window s t U V)

/-- All isotropy above the window fixes every frame. -/
theorem trivialInertia (ho : IsOpenMap W.obj) (hc : W.RespectsArrows) :
    W.TrivialInertia C.Z.proj C.act :=
  C.charts.trivialInertia C.F C.germ C.Z C.base W ho hc

/-- Descent directly on the principal covering of `PeriodFrames`. -/
theorem originalDescent (ho : IsOpenMap W.obj) (hc : W.RespectsArrows) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison C.Z.proj C.act v) :=
  C.charts.originalDescent C.F C.germ C.Z C.base W ho hc C.covering C.laws

end Q478.Twelve.PeriodFrames.FrameCover
end Charts

namespace Positive.PathGeneration.ComplexAtlas
open AlgebraicGeometry CategoryTheory Bridge434.Cech
attribute [local instance] discreteGL discreteGL_spec
variable {S : Scheme.{0}} {D : Atlas S} (J : ComplexAtlas D)
    {I G P E M U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [Group G] [MulAction G P] [AddCommGroup E] [Module ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [AddCommGroup M] [Module ℝ M]
    {O : I → Set J.obj.ratPt} {f : I → J.obj.ratPt → P}

/-- On actual atlas points the unit, composition, action laws, and both
coverings are constructed from the charts and a common coordinate space. -/
theorem originalDescent_of_charts (A : Charts G O f J.source J.target)
    (hO : ∀ x, ∃ i, x ∈ O i) (F : PeriodCoord G E M O f)
    (W : Window J.source J.target U V) (ho : IsOpenMap W.obj) (hc : W.RespectsArrows) :
    ∃ (C : FrameCover G E M O f J.source J.target J.identityPt J.composition)
      (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison C.Z.proj C.act v) := by
  obtain ⟨C⟩ := FrameCover.exists_of_charts A hO F (J.unit.continuous_pt _) J.es J.et J.composition
  exact ⟨C,C.originalDescent W ho hc⟩

/-- For connected charts on a saturated-connected atlas, take the actual
centralizer on one chart as the reference space. -/
theorem originalDescent_of_connected_charts (A : Charts G O f J.source J.target)
    (hconn : ∀ i, IsConnected (O i)) (hO : ∀ x, ∃ i, x ∈ O i)
    (hsat : SaturatedConnected J.source J.target) (i₀ : I)
    (W : Window J.source J.target U V) (ho : IsOpenMap W.obj) (hc : W.RespectsArrows) :
    let N := ↥(centralSpace ℝ E (chartFixers G ((O i₀).domRestrict (f i₀))))
    ∃ (C : FrameCover G E N O f J.source J.target J.identityPt J.composition)
      (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison C.Z.proj C.act v) := by
  obtain ⟨F⟩ := period_connected_coord (E := E) A.hf A.ho A.hs A.ht A.os A.ot A.change i₀
    (period_chain A.ho hconn hO J.identityPt J.es J.et hsat i₀)
  exact J.originalDescent_of_charts A hO F W ho hc

open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.Geo

/-- A pointwise orbit condition on the actual groupoid gives the charts used
above. Apply analytic continuation on the object space through an inverse of
`J.source`. This needs no normality or quasi-projectivity assumption on `D.R`. -/
theorem charts_of_orbit [IsAffine D.U] [Countable G] [TopologicalSpace P] [Plots P] [T2Space P]
    (hz : LocallyHolSeparated P)
    (hn : ∀ x : D.U, IsDomain (D.U.Os x) ∧ IsIntegrallyClosed (D.U.Os x))
    (ho : ∀ i, IsOpen (O i)) (hc : ∀ i, IsConnected (O i))
    (hs : ∀ (g : G) (z : P), HolAt (fun d : P => g • d) z)
    (hh : ∀ i, ∀ y, HolAt ((O i).domRestrict (f i)) y)
    (orbit : ∀ i j r, J.source r ∈ O i → J.target r ∈ O j →
      ∃ g : G, g • f i (J.source r) = f j (J.target r)) :
    Charts G O f J.source J.target := by
  have : IsSFT J.obj.π := J.objFT
  have : IsQuasiProjective J.obj.π := IsQuasiProjective.of_affine J.obj.π
  have src : IsLocalHomeomorph J.source := HolIsoAt.isLocalHomeomorph J.src.holIsoAt_pt
  have tgt : IsLocalHomeomorph J.target := HolIsoAt.isLocalHomeomorph J.tgt.holIsoAt_pt
  refine ⟨ho,fun i => ret_chart_continuation_general J.obj hn hz (ho i) (hc i) hs (hh i),
    src.continuous,tgt.continuous,src.isOpenMap,tgt.isOpenMap,?_⟩
  intro i j r hi hj
  obtain ⟨l,hl,hl₁,hl₂⟩ := (J.src.holIsoAt_pt r).exists_inverse
  have htl : ∀ᶠ y in 𝓝 (J.source r), J.target (l y) ∈ O j := by
    apply (tgt.continuous.continuousAt.comp hl.continuousAt).eventually
    have he : l (J.source r) = r := hl₁.self_of_nhds
    exact (ho j).mem_nhds (by simpa only [Function.comp_apply,he] using hj)
  have hsub : {y | y ∈ O i ∧ J.target (l y) ∈ O j ∧ HolAt l y ∧ J.source (l y) = y} ∈
      𝓝 (J.source r) :=
    inter_mem ((ho i).mem_nhds hi) (htl.and (hl.eventually.and hl₂))
  have := ret_ratPt_locallyPathConnected J.obj
  obtain ⟨B,⟨hB,hr,hcon⟩,h⟩ :=
    (LocallyConnectedSpace.open_connected_basis (J.source r)).mem_iff.mp hsub
  let p : B → O i := fun y => ⟨y.val,(h y.property).1⟩
  let q : B → O j := fun y => ⟨J.target (l y.val),(h y.property).2.1⟩
  have hp : ∀ y, HolAt p y := fun _ => regAt_subtype.mpr regAt_subtype_val
  have hq : ∀ y, HolAt q y := fun y => regAt_subtype.mpr
    ((J.tgt.regAt_pt _).comp ((h y.property).2.2.1.comp regAt_subtype_val))
  have horb (y : B) : ∃ g : G, g • f i (p y).val = f j (q y).val := by
    have hy := h y.property
    have h' := orbit i j (l y.val) (by rw [hy.2.2.2]; exact hy.1) hy.2.1
    rw [hy.2.2.2] at h'
    exact h'
  have := ret_ratPt_compact_local J.obj
  have : BaireSpace B := hB.baireSpace
  have : Nonempty B := ⟨⟨J.source r,hr⟩⟩
  obtain ⟨g,hg⟩ := exists_global_change
    (source := fun g : G => fun y => g • f i (p y).val) (target := fun y => f j (q y).val)
    (fun g => continuous_iff_continuousAt.mpr fun y =>
      ((hs g _).comp ((hh i _).comp (hp y))).continuousAt)
    (continuous_iff_continuousAt.mpr fun y => ((hh j _).comp (hq y)).continuousAt) horb
    (ret_period_extend_general (f := (O i).domRestrict (f i)) (t := (O j).domRestrict (f j))
      (p := p) (q := q) J.obj hn hz hB hcon hs (hh i) (hh j) hp hq)
  refine ⟨g,?_⟩
  filter_upwards [(hB.preimage src.continuous).mem_nhds hr,hl₁] with a ha hea
  change l (J.source a) = a at hea
  have he : g • f i (J.source a) = f j (J.target (l (J.source a))) := congrFun hg ⟨_,ha⟩
  rwa [hea] at he

/-- Descend from holomorphic lifts with pointwise orbit agreement. The output
keeps the frame covering, hence also its deck action and equivariance. -/
theorem originalDescent_of_orbit [IsAffine D.U] [Countable G] [TopologicalSpace P]
    [Plots P] [T2Space P] (hz : LocallyHolSeparated P)
    (hn : ∀ x : D.U, IsDomain (D.U.Os x) ∧ IsIntegrallyClosed (D.U.Os x))
    (hop : ∀ i, IsOpen (O i)) (hconn : ∀ i, IsConnected (O i)) (hO : ∀ x, ∃ i, x ∈ O i)
    (hs : ∀ (g : G) (z : P), HolAt (fun d : P => g • d) z)
    (hh : ∀ i, ∀ y, HolAt ((O i).domRestrict (f i)) y)
    (orbit : ∀ i j r, J.source r ∈ O i → J.target r ∈ O j →
      ∃ g : G, g • f i (J.source r) = f j (J.target r))
    (hsat : SaturatedConnected J.source J.target) (i₀ : I)
    (W : Window J.source J.target U V) (ho : IsOpenMap W.obj) (hc : W.RespectsArrows) :
    let N := ↥(centralSpace ℝ E (chartFixers G ((O i₀).domRestrict (f i₀))))
    ∃ (C : FrameCover G E N O f J.source J.target J.identityPt J.composition)
      (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison C.Z.proj C.act v) :=
  J.originalDescent_of_connected_charts (J.charts_of_orbit hz hn hop hconn hs hh orbit)
    hconn hO hsat i₀ W ho hc

open CategoryTheory.Limits
variable {T B : SchFT ℂ} (u : T ⟶ J.obj) (g : T ⟶ B)

/-- On an open subatlas, the existing algebraic `HasAction` property forces
constancy of the coarse map along every arrow in the window. -/
theorem respectsArrows_of_hasAction [Mono u.hom] (ha : HasAction D u.hom g.hom)
    (W : Window J.source J.target T.ratPt B.ratPt) (ho : W.obj = u.pt) (hb : W.base = g.pt) :
    W.RespectsArrows := by
  obtain ⟨a,hg,hu⟩ := ha
  intro x y r hr ht
  rw [ho] at hr ht
  rw [hb]
  have hs' : r.val.hom ≫ D.s = x.val.hom ≫ u.hom :=
    congrArg (fun z : J.obj.ratPt => z.val.hom) hr
  have ht' : r.val.hom ≫ D.t = y.val.hom ≫ u.hom :=
    congrArg (fun z : J.obj.ratPt => z.val.hom) ht
  let l := pullback.lift r.val.hom y.val.hom ht'
  have hl : l ≫ a = x.val.hom := by
    apply (cancel_mono u.hom).mp
    rw [Category.assoc,hu,← Category.assoc,show l ≫ pullback.fst _ _ = _ from pullback.lift_fst ..]
    exact hs'
  apply Subtype.ext
  apply Scheme.pt.ext
  change x.val.hom ≫ g.hom = y.val.hom ≫ g.hom
  rw [← hl,Category.assoc,hg,← Category.assoc,show l ≫ pullback.snd _ _ = _ from pullback.lift_snd ..]

/-- The scheme-theoretic open window of §4.2. The map to the double overlap
is automatically étale over its second projection. Its surjectivity suffices
for complex arrows between all pairs of lifts of a coarse point. -/
theorem window_of_open [IsOpenImmersion u.hom] [Etale g.hom] [Surjective g.hom]
    (a : pullback D.t u.hom ⟶ T.X)
    (hg : a ≫ g.hom = pullback.snd D.t u.hom ≫ g.hom)
    (hu : a ≫ u.hom = pullback.fst D.t u.hom ≫ D.s)
    (hsur : Surjective (pullback.lift a (pullback.snd D.t u.hom) hg)) :
    ∃ W : Window J.source J.target T.ratPt B.ratPt,
      W.obj = u.pt ∧ W.base = g.pt ∧ IsOpenMap W.obj ∧ W.RespectsArrows := by
  let k := pullback.lift a (pullback.snd D.t u.hom) hg
  have : Surjective k := hsur
  have : Etale k := by
    have : Etale (k ≫ pullback.snd g.hom g.hom) := by
      dsimp only [k]
      rw [pullback.lift_snd]
      infer_instance
    exact Etale.of_comp k (pullback.snd g.hom g.hom)
  have overlap (x y : T.ratPt) (h : g.pt x = g.pt y) :
      ∃ r, J.source r = u.pt x ∧ J.target r = u.pt y := by
    have he : x.val.hom ≫ g.hom = y.val.hom ≫ g.hom :=
      congrArg (fun z : B.ratPt => z.val.hom) h
    let z : (pullback g.hom g.hom).pt ℂ := ⟨pullback.lift x.val.hom y.val.hom he⟩
    obtain ⟨w,hw⟩ := k.ac_surjective z
    have hkw : w.hom ≫ k = z.hom := congrArg Scheme.pt.hom hw
    have h₁ := congrArg (fun b => b ≫ pullback.fst g.hom g.hom) hkw
    have h₂ := congrArg (fun b => b ≫ pullback.snd g.hom g.hom) hkw
    dsimp only [k,z] at h₁ h₂
    rw [Category.assoc,pullback.lift_fst,pullback.lift_fst] at h₁
    rw [Category.assoc,pullback.lift_snd,pullback.lift_snd] at h₂
    let ρ := w.hom ≫ pullback.fst D.t u.hom
    have hs' : ρ ≫ D.s = x.val.hom ≫ u.hom := by
      rw [show ρ = _ from rfl,Category.assoc,← hu,← Category.assoc,h₁]
    have ht' : ρ ≫ D.t = y.val.hom ≫ u.hom := by
      rw [show ρ = _ from rfl,Category.assoc,pullback.condition,← Category.assoc,h₂]
    refine ⟨⟨⟨ρ⟩,?_⟩,Subtype.ext (Scheme.pt.ext hs'),Subtype.ext (Scheme.pt.ext ht')⟩
    apply Scheme.pt.ext
    change ρ ≫ D.s ≫ J.base = _
    rw [← Category.assoc,hs',Category.assoc,show u.hom ≫ J.base = _ from u.over]
    exact congrArg Scheme.pt.hom x.property
  let W : Window J.source J.target T.ratPt B.ratPt :=
    ⟨g.pt,u.pt,u.continuous_pt _,HolIsoAt.isLocalHomeomorph g.holIsoAt_pt,g.ac_surjective,overlap⟩
  exact ⟨W,rfl,rfl,(u.isOpenEmbedding_pt _).isOpenMap,
    J.respectsArrows_of_hasAction u g ⟨a,hg,hu⟩ W rfl rfl⟩

/-- A Cartesian coarse open yields the backwards action and the window.
Only the part of the coarse relation lying over this open has to be in the
image of the atlas arrows. The coarse morphism may differ from `D.p`. -/
theorem window_of_coarse [Etale g.hom] [Surjective g.hom] {Z : Scheme.{0}}
    (p : D.U ⟶ Z) (j : B.X ⟶ Z) [IsOpenImmersion j]
    (pb : IsPullback u.hom g.hom p j) (hover : D.s ≫ p = D.t ≫ p)
    (hsur : ∀ z : ↥(pullback p p : Scheme.{0}), pullback.fst p p z ∈ Set.range u.hom →
      z ∈ Set.range (pullback.lift D.s D.t hover)) :
    HasAction D u.hom g.hom ∧ ∃ W : Window J.source J.target T.ratPt B.ratPt,
      W.obj = u.pt ∧ W.base = g.pt ∧ IsOpenMap W.obj ∧ W.RespectsArrows := by
  have : IsOpenImmersion u.hom := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    pb.flip inferInstance
  let a := pb.lift (pullback.fst D.t u.hom ≫ D.s) (pullback.snd D.t u.hom ≫ g.hom) (by
    rw [Category.assoc,hover,← Category.assoc,pullback.condition,Category.assoc,pb.w,Category.assoc])
  have hu : a ≫ u.hom = pullback.fst D.t u.hom ≫ D.s := IsPullback.lift_fst ..
  have hg : a ≫ g.hom = pullback.snd D.t u.hom ≫ g.hom := IsPullback.lift_snd ..
  refine ⟨⟨a,hg,hu⟩,J.window_of_open u g a hg hu ?_⟩
  let k := pullback.lift a (pullback.snd D.t u.hom) hg
  let d := pullback.lift D.s D.t hover
  let b := pullback.lift (pullback.fst g.hom g.hom ≫ u.hom)
    (pullback.snd g.hom g.hom ≫ u.hom) (by
      rw [Category.assoc,pb.w,← Category.assoc,pullback.condition,Category.assoc,
        Category.assoc,pb.w])
  have hbf : b ≫ pullback.fst p p = pullback.fst g.hom g.hom ≫ u.hom := pullback.lift_fst ..
  have hbs : b ≫ pullback.snd p p = pullback.snd g.hom g.hom ≫ u.hom := pullback.lift_snd ..
  let l := pullback.fst b d
  let r := pullback.snd b d
  have hsrc : r ≫ D.s = l ≫ pullback.fst g.hom g.hom ≫ u.hom := by
    rw [← hbf,← Category.assoc,show l ≫ b = r ≫ d from pullback.condition,
      Category.assoc,show d ≫ pullback.fst p p = _ from pullback.lift_fst ..]
  have htgt : r ≫ D.t = (l ≫ pullback.snd g.hom g.hom) ≫ u.hom := by
    rw [Category.assoc,← hbs,← Category.assoc,show l ≫ b = r ≫ d from pullback.condition,
      Category.assoc,show d ≫ pullback.snd p p = _ from pullback.lift_snd ..]
  let c := pullback.lift r (l ≫ pullback.snd g.hom g.hom) htgt
  have hck : c ≫ k = l := by
    apply pullback.hom_ext
    · apply (cancel_mono u.hom).mp
      rw [Category.assoc c k _,show k ≫ pullback.fst g.hom g.hom = a from pullback.lift_fst ..,
        Category.assoc,hu,← Category.assoc,show c ≫ pullback.fst D.t u.hom = r from pullback.lift_fst ..,
        Category.assoc,hsrc]
    · rw [Category.assoc,show k ≫ pullback.snd g.hom g.hom = _ from pullback.lift_snd ..]
      exact pullback.lift_snd ..
  constructor
  intro z
  have hz : z ∈ Set.range (pullback.fst b d) := by
    rw [Scheme.Pullback.range_fst]
    apply hsur (b z)
    exact ⟨pullback.fst g.hom g.hom z,congrArg (fun m => m z) hbf.symm⟩
  obtain ⟨w,hw⟩ := hz
  exact ⟨c w,(congrArg (fun m => m w) hck).trans hw⟩

end Positive.PathGeneration.ComplexAtlas

#print axioms Positive.PathGeneration.Window.identity_germ
#print axioms Positive.PathGeneration.Window.TrivialInertia.same_endpoints
#print axioms Positive.TransportAdapter.Charts.transport_of_identity_germ
#print axioms Positive.TransportAdapter.Charts.matrix_of_identity_germ
#print axioms Q478.Twelve.PeriodFrames.FrameCover.trivialInertia
#print axioms Q478.Twelve.PeriodFrames.FrameCover.originalDescent
#print axioms Positive.PathGeneration.ComplexAtlas.originalDescent_of_connected_charts
#print axioms Positive.PathGeneration.ComplexAtlas.originalDescent_of_orbit
#print axioms Positive.PathGeneration.ComplexAtlas.window_of_open
#print axioms Positive.PathGeneration.ComplexAtlas.window_of_coarse
end
