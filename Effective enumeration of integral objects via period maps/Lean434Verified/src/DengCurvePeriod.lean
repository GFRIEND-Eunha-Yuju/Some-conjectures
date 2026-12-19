import QuotientLift
import PeriodSearch
import TheoremSixNormal
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSEnergy
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import Mathlib.Analysis.Analytic.Polynomial

/-! # Entire curves in finite period windows

Pull the actual local representatives back to affine analytic space. On an
open connected overlap the countable orbit test gives one change of marking,
by Baire and analytic continuation of the projections. Continue *germs*, not
values: no free or properly discontinuous action on the flags is required.
The horizontal Schwarz estimate on arbitrarily large balls then makes the
lift constant. Only local discreteness, not immersion everywhere, is needed
to conclude that the original map was constant.
-/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TheoremSix
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    {n : ℕ}

namespace CurvePeriod

/-- Schwarz on balls of unbounded radius, with no bound on the image. -/
theorem horizontal_entire_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Flag M} (h : ∀ z, HAt F z) (x y : E) : F x = F y := by
  by_contra ne
  have hu : ({F y} : Set (Flag M))ᶜ ∈ 𝓝 (F x) := isOpen_compl_singleton.mem_nhds ne
  obtain ⟨δ, hd, hr⟩ := Flag.radius E hu
  have hy := hr F x (dist y x / δ) rfl (fun z _ ↦ Horizontal.lineAt (h z)) y
    (by rw [div_mul_cancel₀ _ hd.ne'])
  exact hy rfl

private theorem rigid {U : Set (Cn n)} {F B : Cn n → Flag M} {x : Cn n}
    (hc : IsPreconnected U) (hf : ∀ z ∈ U, HAt F z) (hb : ∀ z ∈ U, HAt B z)
    (hx : x ∈ U) (he : F =ᶠ[𝓝 x] B) : EqOn F B U := by
  intro y hy
  apply Flag.P_injective
  funext i
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz ↦ Horizontal.analyticAt_P (hf z hz) i)
    (fun z hz ↦ Horizontal.analyticAt_P (hb z hz) i) hc hx (he.fun_comp (Flag.P · i)) hy

/-- One marking suffices on a connected overlap, even at ramification points. -/
private theorem overlap (hm : Prescribed.Translates G M) {U : Set (Cn n)}
    {F B : Cn n → Flag M} (ho : IsOpen U) (hc : IsConnected U)
    (hf : ∀ z ∈ U, HAt F z) (hb : ∀ z ∈ U, HAt B z)
    (he : ∀ z ∈ U, ∃ g : G, F z = g • B z) : ∃ g : G, EqOn F (fun z ↦ g • B z) U := by
  let : Nonempty U := hc.nonempty.to_subtype
  let : BaireSpace U := ho.baireSpace
  let b (g : G) (z : Cn n) := g • B z
  have bg (g) : ∀ z ∈ U, HAt (b g) z := fun z hz ↦ hm g B z (hb z hz)
  have cont {f : Cn n → Flag M} (h : ∀ z ∈ U, HAt f z) : Continuous (U.domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp fun z hz ↦
      (Horizontal.continuousAt (h z hz)).continuousWithinAt
  obtain ⟨g,hg⟩ := Q478.Res.exists_chart_translate (U.domRestrict F)
    (fun g ↦ U.domRestrict (b g)) (cont hf) (fun g ↦ cont (bg g))
    (fun z ↦ he z z.property) (by
      rintro g ⟨z,hz⟩
      have eq : F =ᶠ[𝓝 z.val] b g := by
        filter_upwards [ho.isOpenMap_subtype_val.image_mem_nhds
          (mem_interior_iff_mem_nhds.mp hz)] with w hw
        obtain ⟨t,ht,rfl⟩ := hw
        exact ht
      exact funext fun w ↦ rigid hc.isPreconnected hf (bg g) z.property eq w.property)
  exact ⟨g,fun z hz ↦ congrFun hg ⟨z,hz⟩⟩

open Q478.Res.LiftGerm in
/-- Continue local horizontal flags along all of `ℂⁿ`. The output records the
actual germ of the selected translate, not just equality of orbits. -/
theorem continue_entire (hm : Prescribed.Translates G M)
    (W : Cn n → Set (Cn n)) (B : Cn n → Cn n → Flag M)
    (ho : ∀ i, IsOpen (W i)) (hi : ∀ i, i ∈ W i) (hh : ∀ i z, z ∈ W i → HAt (B i) z)
    (he : ∀ i j z, z ∈ W i → z ∈ W j → ∃ g : G, B i z = g • B j z) :
    ∃ F : Cn n → Flag M, (∀ z, HAt F z) ∧
      ∀ x, ∃ (i : Cn n) (g : G), x ∈ W i ∧ F =ᶠ[𝓝 x] (fun z ↦ g • B i z) := by
  let R (i) := connectedComponentIn (W i) i
  have ro (i) : IsOpen (R i) := (ho i).connectedComponentIn
  have ri (i) : i ∈ R i := mem_connectedComponentIn (hi i)
  have sub (i) : R i ⊆ W i := connectedComponentIn_subset _ _
  let b (i) (g : G) (z) := g • B i z
  have bh (i g) : ∀ z ∈ R i, HAt (b i g) z := fun z hz ↦ hm g (B i) z (hh i z (sub i hz))
  have cov : IsCoveringMap (Point.base : Point R b → Cn n) := by
    refine Q478.Res.LiftGerm.covering ro (fun y ↦ ⟨y,ri y⟩) ?_ ?_
    · intro i j a y hy hj
      obtain ⟨D,⟨hD,hyD,cD⟩,sd⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
        (((ro i).inter (ro j)).mem_nhds ⟨hy,hj⟩)
      obtain ⟨g,eg⟩ := overlap (F := b i a) (B := B j) hm hD cD
        (fun z hz ↦ bh i a z (sd hz).1) (fun z hz ↦ hh j z (sub j (sd hz).2)) (by
          intro z hz
          obtain ⟨k,hk⟩ := he i j z (sub i (sd hz).1) (sub j (sd hz).2)
          exact ⟨a * k, by rw [mul_smul, ← hk]⟩)
      exact ⟨g,(hD.eventually_mem hyD).mono fun _ hw ↦ eg hw⟩
    · intro i a c y hy e
      exact rigid isPreconnected_connectedComponentIn (bh i a) (bh i c) hy e
  let d := sectionAt R b 0 1 ⟨0,ri 0⟩
  obtain ⟨t,⟨_,ht⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id (Cn n)) 0 d rfl
  have base (z) : (t z).base = z := congrFun ht z
  let F (z) := (t z).germ.value
  have rep (x) : ∃ (i : Cn n) (g : G), x ∈ W i ∧ F =ᶠ[𝓝 x] b i g := by
    obtain ⟨i,g,hx,hg⟩ := (t x).represented
    refine ⟨i,g,sub i (base x ▸ hx),?_⟩
    have hs : t x ∈ sheet R b i g := ⟨hx,hg⟩
    filter_upwards [t.continuous.continuousAt.eventually
      ((sheet_open i g (ro i)).eventually_mem hs)] with z hz
    exact (congrArg Germ.value hz.2).trans (congrArg (b i g) (base z))
  refine ⟨F,?_,rep⟩
  intro z
  obtain ⟨i,g,hz,eg⟩ := rep z
  exact (hm g (B i) z (hh i z hz)).congr (eg.symm.fun_comp Flag.fil)

/-- A local discrete horizontal presentation rules out nonconstant holomorphic
maps from affine analytic space. The source of the period map need not be smooth. -/
theorem affine_eq {Y : SchFT ℂ} (hm : Prescribed.Translates G M)
    (obs : Y.ratPt → Quotient (MulAction.orbitRel G (Flag M)))
    (loc : ∀ x : Y.ratPt, ∃ (A : Set Y.ratPt) (q : Y.ratPt → Flag M),
      IsOpen A ∧ x ∈ A ∧ HolOn q A ∧ ChartHorizontal A q ∧
      ∀ y ∈ A, Quotient.mk _ (q y) = obs y ∧ (∀ᶠ w in 𝓝 y, q w = q y → w = y))
    (p : Cn n → Y.ratPt) (hp : ∀ z, HolAt p z) (x y : Cn n) : p x = p y := by
  choose A q ho hi hq hh hl using loc
  let W (i) := p ⁻¹' A (p i)
  let B (i) := q (p i) ∘ p
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun z ↦ (hp z).continuousAt
  have hor (i z) (hz : z ∈ W i) : HAt (B i) z := by
    have h : ChartHorizontal (W i) (B i) := ChartHorizontal.comp (hh (p i)) (ho _) (hq _) (p := p) (D := W i)
      (fun z _ ↦ hp z) (fun _ h ↦ h)
    exact h (RegChart.refl .hol (Cn n)) z (mem_univ _) hz
  obtain ⟨F,hF,rep⟩ := continue_entire hm W B (fun i ↦ (ho _).preimage cp)
    (fun i ↦ hi (p i)) hor (by
      intro i j z hzi hzj
      have e := (hl (p i) (p z) hzi).1.trans (hl (p j) (p z) hzj).1.symm
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact e))
      exact ⟨g,hg.symm⟩)
  have lc : IsLocallyConstant p := by
    intro s
    refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
    obtain ⟨i,g,hzW,eg⟩ := rep z
    filter_upwards [eg, cp.continuousAt.eventually (hl (p i) (p z) hzW).2] with w ew hw
    have e : p w = p z := hw (smul_left_cancel g
      (ew.symm.trans ((horizontal_entire_eq hF w z).trans eg.self_of_nhds)))
    exact show p w ∈ s from e.symm ▸ (show p z ∈ s from hz)
  exact lc.apply_eq_of_preconnectedSpace x y

/-! ### Entire parametrizations of the three standard algebraic curves -/

private abbrev basePt := Sp.pt (.id ℂ)

private theorem hol_a1 (z : ℂ) : HolAt (A1.ptEquiv basePt).symm z := by
  have e (w : ℂ) : ((A1.ptEquiv basePt).symm w).val =
      Sp.pt (Polynomial.eval₂RingHom (algebraMap ℂ ℂ) w) := by
    apply A1.pt_ext
    · rw [((A1.ptEquiv basePt).symm w).property, A1.π_eq, Sp.map_pt, Sp.toRingHom_pt]
      ext
      simp
    · rw [← A1.ptEquiv_apply, Equiv.apply_symm_apply]
      change w = (Sp.pt _).evalΓ (Sp.global Polynomial.X)
      simp
  apply regAt_subtype.mpr
  simp only [e]
  exact Sp.regAt_pt_iff.mpr (regAt_pi'.mpr <| Eventually.of_forall fun _ p ↦
    holAt_of_analyticAt (analyticAt_id.aeval_polynomial p))

theorem a1_entire : ∃ p : ℂ → (A1 ℂ).ratPt, (∀ z, HolAt p z) ∧ Function.Surjective p :=
  ⟨_,hol_a1,(A1.ptEquiv basePt).symm.surjective⟩

/-- Lift the complex exponential through the actual open immersion `Gm.toA1`. -/
theorem gm_entire : ∃ p : ℂ → (Gm ℂ).ratPt, (∀ z, HolAt p z) ∧ Function.Surjective p := by
  let p (z : ℂ) := (Gm.ptEquiv basePt).symm (Units.mk0 _ (Complex.exp_ne_zero z))
  refine ⟨p,fun z ↦ ?_,fun x ↦ ?_⟩
  · apply (Gm.toA1 ℂ).regAt_pt_comp_iff.mp
    have e : (fun t ↦ (Gm.toA1 ℂ).pt (p t)) = (A1.ptEquiv basePt).symm ∘ Complex.exp := by
      funext t
      apply (A1.ptEquiv basePt).injective
      rw [Gm.ptEquiv_toA1_pt,Function.comp_apply,Equiv.apply_symm_apply]
      simp only [Equiv.apply_symm_apply,Units.val_mk0]
    rw [e]
    exact (hol_a1 _).comp (holAt_of_analyticAt analyticAt_cexp)
  · refine ⟨Complex.log ((Gm.ptEquiv basePt) x),(Gm.ptEquiv basePt).symm_apply_eq.mpr ?_⟩
    exact Units.ext (Complex.exp_log ((Gm.ptEquiv basePt) x).ne_zero)

/-- The relative projective line, bundled over `Spec ℂ`. -/
abbrev projectiveLine : SchFT ℂ where
  X := ProjectiveLine (Sp ℂ)
  π := ProjectiveLine.π (Sp ℂ)
  sft := {}

private theorem projectiveLine_reduced : AlgebraicGeometry.IsReduced projectiveLine.X := by
  have : Smooth projectiveLine.π := by
    change Smooth (prod.fst : Sp ℂ ⨯ PSpace (Fin 2) ⟶ Sp ℂ)
    apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
      (PSpace.relChart _) (PSpace.iSup_relChart _)
    intro i
    rw [← PSpace.relChartIso_hom_over]
    infer_instance
  exact Smooth.isReduced projectiveLine.π

/-- The first polynomial chart is analytically dense: in the other chart
it contains every point at nonzero coordinate, by inversion. -/
theorem projectiveLine_entire :
    ∃ p : ℂ → projectiveLine.ratPt, (∀ z, HolAt p z) ∧ DenseRange p := by
  let j (i : Fin 2) : A1 ℂ ⟶ projectiveLine :=
    ⟨ProjectiveLine.ofPoly ℂ i, ProjectiveLine.ofPoly_π ℂ i⟩
  let p (i : Fin 2) (z : ℂ) := (j i).pt ((A1.ptEquiv basePt).symm z)
  have hp (i z) : HolAt (p i) z := ((j i).regAt_pt _).comp (hol_a1 z)
  have ep (i z) : (p i z).val = ProjectiveLine.mkPt i basePt z := by
    let x := (A1.ptEquiv basePt).symm z
    change (ProjectiveLine.ofPoly ℂ i).pt x.val = _
    rw [ProjectiveLine.ofPoly_pt]
    have hx : (Sp.map Polynomial.C).pt x.val = basePt := x.property
    have hx' : x.val.toRingHom Polynomial.X = z := by
      rw [← Scheme.pt.evalΓ_global]
      exact (A1.ptEquiv basePt).apply_symm_apply z
    rw [hx,hx']
  refine ⟨p 0,hp 0,fun x ↦ ?_⟩
  obtain ⟨i,s,z,hx⟩ := ProjectiveLine.exists_mkPt x.val
  have hs : s = basePt := by
    have he : (ProjectiveLine.π (Sp ℂ)).pt x.val = basePt := x.property
    rwa [hx,ProjectiveLine.π_pt_mkPt] at he
  rw [hs] at hx
  rw [show x = p i z from Subtype.ext (hx.trans (ep i z).symm)]
  by_cases hi : i = 0
  · subst i
    exact subset_closure (mem_range_self z)
  have h : MapsTo (p i) ({0}ᶜ : Set ℂ) (range (p 0)) := by
    intro w hw
    refine ⟨w⁻¹,Subtype.ext ?_⟩
    rw [ep,ep]
    exact (ProjectiveLine.mkPt_eq_iff (Ne.symm hi) _ _ _ _).mpr ⟨rfl,inv_mul_cancel₀ hw⟩
  exact h.closure (continuous_iff_continuousAt.mpr fun w ↦ (hp i w).continuousAt)
    (dense_compl_singleton (0 : ℂ) z)

end CurvePeriod

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀}
attribute [local instance] FinitePatch.onto FinitePatch.et FinitePatch.qp FinitePatch.aff
  FinitePatch.inc FinitePatch.sm

namespace SelectedFrame
variable {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- Pull back each discrete flag fibre along the actual sheet embedding.
This also covers the critical points of the representative. -/
theorem Sheet.period_discrete {F : SelectedFrame G H L f P} {K : P.Shrink}
    (D : F.Sheet K) (p : Flag M) : IsDiscrete (D.c.target ∩ D.period ⁻¹' {p}) := by
  let u := D.c.target.domRestrict D.atlas
  have cu : Continuous u := continuousOn_iff_continuous_domRestrict.mp fun _ hz ↦
    (D.holIsoAt_atlas hz).holAt.continuousAt.continuousWithinAt
  have inj : Function.Injective u := by
    intro x y e
    have h : D.c.symm x.val = D.c.symm y.val :=
      (K.patch.v.isOpenEmbedding_pt (Sp.pt (.id ℂ))).isEmbedding.injective e
    apply Subtype.ext
    exact (D.c.right_inv x.property).symm.trans ((congrArg D.c h).trans (D.c.right_inv y.property))
  have hd := (F.discrete D.i p).preimage cu.continuousOn inj
  exact (hd.image IsInducing.subtypeVal).mono fun z hz ↦ ⟨⟨z,hz.1⟩,⟨D.mem hz.1,hz.2⟩,rfl⟩

include F in
/-- The map may cross arbitrarily many sheets and need not lift to the
finite étale chart. The continuation is performed on the parameter space. -/
theorem affine_eq_shrink (hm : Prescribed.Translates G M) (K : P.Shrink)
    (p : Cn n → K.patch.O.ratPt) (hp : ∀ z, HolAt p z) (x y : Cn n) : p x = p y := by
  refine CurvePeriod.affine_eq hm (F.period ∘ K.j.pt) ?_ p hp x y
  intro z
  obtain ⟨u,hu⟩ := K.patch.g.ac_surjective z
  obtain ⟨D,hs,-⟩ := F.sheet_through K u
  have hz : z ∈ D.c.target := by rw [← hu, ← D.etale]; exact D.c.map_source hs
  exact ⟨D.c.target,D.period,D.c.open_target,hz,fun _ hw ↦ D.hol hw,D.horizontal,
    fun _ hw ↦ ⟨D.lift hw,isolated_of_discrete_lift D.c.open_target D.period_discrete hw⟩⟩

include F in
/-- The original window itself, without throwing away any points. -/
theorem affine_eq (hm : Prescribed.Translates G M) (p : Cn n → P.O.ratPt)
    (hp : ∀ z, HolAt p z) (x y : Cn n) : p x = p y := by
  let K : P.Shrink := ⟨P,𝟙 _,𝟙 _,denseRange_id,denseRange_id,
    IsPullback.id_horiz P.g.hom,(Category.id_comp _).symm⟩
  exact F.affine_eq_shrink hm K p hp x y

end SelectedFrame

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable (C : PolarizedCover J)

/-- The needed compatibility follows from the original polarization. -/
theorem curve_translates : Prescribed.Translates C.Γ C.M :=
  Prescribed.translates_action (complexRep C.b C.Γ)
    (iso_of_polarization C.b C.Q C.c C.form (subgroup_preserves C.Q C.Γ C.pres))

include C in
/-- The unreduced atlas as well, allowing plots through singular strata. -/
theorem atlas_affine_eq (p : Cn n → J.obj.ratPt) (hp : ∀ z, HolAt p z) (x y : Cn n) :
    p x = p y := by
  let L := J.liftReduced C.selected
  have hor : ∀ z, (L z).BranchHorizontal := J.branchHorizontal_liftReduced C.horizontal
  have orb : J.GermOrbits C.Γ L := J.germOrbits_liftReduced C.orbits
  let obs (z : J.obj.ratPt) := Quotient.mk (MulAction.orbitRel C.Γ (Flag C.M)) ((L z).extend z)
  refine CurvePeriod.affine_eq C.curve_translates obs ?_ p hp x y
  intro i
  refine ⟨(L i).dom,(L i).extend,(L i).isOpen,(L i).mem,
    fun _ hz ↦ (L i).hol_extend hz,?_,?_⟩
  · intro m c z hz h
    exact (L i).horizontal_plot_of_branches (hor i) (c.symm_regAt hz) h
  · intro z hz
    refine ⟨?_,isolated_of_discrete_lift (L i).isOpen ((L i).discrete_restrict (Subset.refl _)) hz⟩
    have he := orb z i (J.identityPt z)
    rw [J.es,J.et] at he
    refine Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ?_))
    rw [(L i).extend_eq hz,
      (L z).extend_eq (L z).mem]
    exact he (L z).mem hz

include C in
/-- Construct the selected frames from the cover itself. -/
theorem patch_affine_eq (I : ImmersedPatch J) (p : Cn n → I.patch.O.ratPt)
    (hp : ∀ z, HolAt p z) (x y : Cn n) : p x = p y := by
  let := finiteDimensional_real C.b
  obtain ⟨F,-⟩ := C.exists_immersed_frames I
  exact F.affine_eq C.curve_translates p hp x y

end PolarizedCover

namespace RealLocalLift
variable (L : RealLocalLift J) (I : ImmersedPatch J)
include L

/-- An entire curve in the original atlas (with no smoothness assumption). -/
theorem atlas_entire_eq (p : ℂ → J.obj.ratPt) (hp : ∀ z, HolAt p z) (x y : ℂ) : p x = p y :=
  L.cover.atlas_affine_eq (fun z : Cn 1 ↦ p (z 0))
    (fun _ ↦ (hp _).comp (regAt_apply 0)) (fun _ ↦ x) (fun _ ↦ y)

/-- Brody obstruction on the entire quotient window, not one fixed sheet. -/
theorem patch_entire_eq (p : ℂ → I.patch.O.ratPt) (hp : ∀ z, HolAt p z) (x y : ℂ) :
    p x = p y :=
  L.cover.patch_affine_eq I (fun z : Cn 1 ↦ p (z 0))
    (fun _ ↦ (hp _).comp (regAt_apply 0)) (fun _ ↦ x) (fun _ ↦ y)

/-- The analytic multiplicative group via its exponential parametrization.
No regularity at zero or infinity is assumed. -/
theorem patch_punctured_eq (p : ℂ → I.patch.O.ratPt) (hp : ∀ z ≠ 0, HolAt p z)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : p x = p y := by
  have h := L.patch_entire_eq I (p ∘ Complex.exp)
    (fun z ↦ (hp _ (Complex.exp_ne_zero z)).comp (holAt_of_analyticAt analyticAt_cexp))
    (Complex.log x) (Complex.log y)
  simpa only [Function.comp_apply, Complex.exp_log hx, Complex.exp_log hy] using h

/-- Positive algebraic dimension excludes even analytically dense entire
parametrizations, with no nontriviality hypothesis on the point set. -/
theorem patch_not_denseRange (p : ℂ → I.patch.O.ratPt) (hp : ∀ z, HolAt p z) :
    ¬ DenseRange p := by
  intro hd
  have h : (range p).Subsingleton := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact L.patch_entire_eq I p hp x y
  have e := denseRange_iff_closure_range.mp hd
  rw [h.finite.isClosed.closure_eq] at e
  exact (not_le.mpr I.patch.pos) ((Output.FiniteAtlas.finite_ratPt_iff_dimension _).mp
    (finite_univ_iff.mp (e ▸ h.finite)))

/-- A dense entire curve in the source precludes a dominant algebraic map
onto the patch. No reducedness of the source is needed here. -/
theorem patch_not_dominant {Y : SchFT ℂ} (p : ℂ → Y.ratPt) (hp : ∀ z, HolAt p z)
    (hd : DenseRange p) (f : Y ⟶ I.patch.O) : ¬ IsDominant f.hom := by
  intro hf
  apply L.patch_not_denseRange I (f.pt ∘ p) (fun z ↦ (f.regAt_pt _).comp (hp z))
  exact (f.denseRange_complex_pt (Sp.pt (.id ℂ)) ((isDominant_iff _).mp hf)).comp hd
    (f.continuous_pt _)

/-- For reduced sources the constancy is scheme-theoretic, not merely on points. -/
theorem patch_factors_of_dense {Y : SchFT ℂ} [AlgebraicGeometry.IsReduced Y.X]
    (p : ℂ → Y.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p) (f : Y ⟶ I.patch.O) :
    ∃ a : I.patch.O.ratPt, f = Y.toBase ≫ I.patch.O.sectionEquiv a := by
  have e : (f.pt : Y.ratPt → I.patch.O.ratPt) = fun _ ↦ f.pt (p 0) :=
    hd.equalizer (f.continuous_pt _) continuous_const (funext fun z ↦
      L.patch_entire_eq I (f.pt ∘ p) (fun w ↦ (f.regAt_pt _).comp (hp w)) z 0)
  refine ⟨f.pt (p 0),SFT.Hom.ext_ratPt _ _ fun x ↦ ?_⟩
  rw [SFT.pt_comp,SFT.pt_sectionEquiv]
  exact congrFun e x

theorem patch_A1_factors (f : A1 ℂ ⟶ I.patch.O) :
    ∃ a : I.patch.O.ratPt, f = (A1 ℂ).toBase ≫ I.patch.O.sectionEquiv a := by
  let := Smooth.isReduced (A1 ℂ).π
  obtain ⟨p,hp,hd⟩ := CurvePeriod.a1_entire
  exact L.patch_factors_of_dense I p hp hd.denseRange f

theorem patch_Gm_factors (f : Gm ℂ ⟶ I.patch.O) :
    ∃ a : I.patch.O.ratPt, f = (Gm ℂ).toBase ≫ I.patch.O.sectionEquiv a := by
  let := Smooth.isReduced (Gm ℂ).π
  obtain ⟨p,hp,hd⟩ := CurvePeriod.gm_entire
  exact L.patch_factors_of_dense I p hp hd.denseRange f

theorem patch_P1_factors (f : CurvePeriod.projectiveLine ⟶ I.patch.O) :
    ∃ a : I.patch.O.ratPt, f = CurvePeriod.projectiveLine.toBase ≫ I.patch.O.sectionEquiv a := by
  let := CurvePeriod.projectiveLine_reduced
  obtain ⟨p,hp,hd⟩ := CurvePeriod.projectiveLine_entire
  exact L.patch_factors_of_dense I p hp hd f

end RealLocalLift
end Positive.Active
end

#print axioms Positive.Active.CurvePeriod.continue_entire
#print axioms Positive.Active.SelectedFrame.Sheet.period_discrete
#print axioms Positive.Active.SelectedFrame.affine_eq_shrink
#print axioms Positive.Active.RealLocalLift.atlas_entire_eq
#print axioms Positive.Active.RealLocalLift.patch_entire_eq
#print axioms Positive.Active.RealLocalLift.patch_punctured_eq
#print axioms Positive.Active.RealLocalLift.patch_not_denseRange
#print axioms Positive.Active.RealLocalLift.patch_not_dominant
#print axioms Positive.Active.RealLocalLift.patch_factors_of_dense
#print axioms Positive.Active.RealLocalLift.patch_A1_factors
#print axioms Positive.Active.RealLocalLift.patch_Gm_factors
#print axioms Positive.Active.RealLocalLift.patch_P1_factors
