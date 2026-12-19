import ImmersedDifferential
import PolarizedDifferential

/-! # Polarized differential on the actual immersed period window

The linear map on flag tangents is defined using the holomorphic scalar probes
of graph coordinates. On smooth test charts it computes the existing graded
Higgs operator. The quotient representatives come from the selected frames.
-/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedDifferential
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {n : ℕ}

namespace ImmersedPolarized
private def coords (M : Model V) :=
  (Module.finBasis ℂ (M.steps → Op V)).equivFun.toContinuousLinearEquiv

private theorem hol_coords (A : Flag M) : HolAt (fun B ↦ coords M (A.chart B)) A := by
  apply regAt_pi.mpr
  intro i
  let l : StrongDual ℂ (M.steps → Op V) :=
    (ContinuousLinearMap.proj i).comp (coords M).toContinuousLinearMap
  exact flag_probe_hol (A,l) A.mem_hood

/-- The derivative of the graph coordinates on intrinsic flag tangents. -/
def graphD (A : Flag M) : Tg A →ₗ[ℂ] (M.steps → Op V) :=
  (coords M).symm.toLinearEquiv.toLinearMap.comp
    (derHol (fun B ↦ coords M (A.chart B)) A)

theorem graphD_dHol {F : Cn n → Flag M} {z : Cn n} (h : HolAt F z) (u : Cn n) :
    graphD (F z) (dHol F z ((tgModel z).symm u)) =
      fderiv ℂ (fun w ↦ (F z).chart (F w)) z u := by
  let g := fun w ↦ (F z).chart (F w)
  have hg : AnalyticAt ℂ g z := analyticAt_flag_chart h (F z).mem_hood
  have hh : HolAt (fun w ↦ coords M (g w)) z := (hol_coords (F z)).comp h
  change (coords M).symm (derHol (fun B ↦ coords M ((F z).chart B)) (F z)
    (dHol F z ((tgModel z).symm u))) = _
  rw [derHol_dHol (hol_coords (F z)) h]
  change (coords M).symm (derHol (fun w ↦ coords M (g w)) z ((tgModel z).symm u)) = _
  rw [derHol_tgModel_symm hh]
  have he := ((coords M).toContinuousLinearMap.hasFDerivAt.comp z
    hg.differentiableAt.hasFDerivAt).fderiv
  change (coords M).symm (fderiv ℂ ((coords M).toContinuousLinearMap ∘ g) z u) = _
  rw [he]
  exact (coords M).symm_apply_apply _

/-- Project the graph derivative onto the degree minus one blocks of the
polarized Hodge splitting at the flag itself. -/
def graded (A : Flag M) : Tg A →ₗ[ℂ] Module.End ℂ V where
  toFun v := ∑ p : M.steps, (A.Q (p.val - 1)).toLinearMap.comp
    ((graphD A v p).toLinearMap.comp (A.Q p.val).toLinearMap)
  map_add' v w := by
    ext a
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      map_add, Pi.add_apply, add_apply, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' r v := by
    ext a
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      map_smul, Pi.smul_apply, smul_apply, LinearMap.smul_apply,
      RingHom.id_apply, Finset.smul_sum]

/-- Exact identity including the ramification locus. -/
theorem graded_dHol {F : Cn n → Flag M} {z : Cn n} (h : HolAt F z)
    (hh : Horizontal (fun w ↦ (F w).fil) z) (u : Cn n) :
    graded (F z) (dHol F z ((tgModel z).symm u)) = lowering F z u := by
  apply LinearMap.ext
  intro a
  simp only [graded, lowering, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    graphD_dHol h]
  unfold Flag.chart
  rw [fderiv_pi (fun (i : M.steps) ↦
    (hh.analyticAt_graph (F z).mem_hood i).differentiableAt)]
  rw [← Finset.sum_attach M.steps]
  rfl

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {q : X → Flag M} {A : Set X}

/-- The graded derivative on the intrinsic complex tangent of the source. -/
def differential (q : X → Flag M) (x : X) : Tg x →ₗ[ℂ] Module.End ℂ V :=
  (graded (q x)).comp (dHol q x)

theorem differential_comp {u : Y → X} {x : Y} (hq : HolAt q (u x)) (hu : HolAt u x) :
    differential (q ∘ u) x = (differential q (u x)).comp (dHol u x) := by
  unfold differential
  rw [show dHol (q ∘ u) x = _ from dHol_comp (f := u) hq hu]
  rfl

theorem differential_chart {c : Chart X (Cn n)} {z : Cn n}
    (hz : z ∈ c.target) (hq : HolAt q (c.symm z))
    (hh : Horizontal (fun w ↦ (q (c.symm w)).fil) z) (u : Cn n) :
    differential q (c.symm z) (dHol c.symm z ((tgModel z).symm u)) =
      lowering (q ∘ c.symm) z u := by
  rw [← LinearMap.comp_apply, ← differential_comp hq (c.symm_regAt hz)]
  exact graded_dHol (F := q ∘ c.symm) (hq.comp (c.symm_regAt hz)) hh u

/-- In every smooth chart the injectivity test is exactly the test for the
usual lowering operator. -/
theorem injective_differential_iff {c : Chart X (Cn n)} {z : Cn n}
    (hz : z ∈ c.target) (hq : HolAt q (c.symm z))
    (hh : Horizontal (fun w ↦ (q (c.symm w)).fil) z) :
    Function.Injective (differential q (c.symm z)) ↔
      Function.Injective (lowering (q ∘ c.symm) z) := by
  have hb := (c.symm.holIsoAt hz).bijective_dHol.comp (tgModel z).symm.bijective
  rw [← Function.Injective.of_comp_iff' (differential q (c.symm z)) hb]
  exact iff_of_eq (congrArg Function.Injective (funext (differential_chart hz hq hh)))

/-- The actual intrinsic polarized derivative is injective on an open dense
subset. No generic-rank assumption is required. -/
theorem differential_open_dense (ho : IsOpen A)
    (hd : ∀ x ∈ A, ∃ n, HasDim x n) (hq : ∀ x ∈ A, HolAt q x)
    (hh : ChartHorizontal A q) (hi : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, q y = q x → y = x) :
    IsOpen {x | x ∈ A ∧ Function.Injective (differential q x)} ∧
    A ⊆ closure {x | x ∈ A ∧ Function.Injective (differential q x)} := by
  let good := {x | x ∈ A ∧ Function.Injective (differential q x)}
  have localGood {n : ℕ} (c : Chart X (Cn n)) : IsOpen (c.target ∩ c.symm ⁻¹' good) ∧
      c.target ∩ c.symm ⁻¹' A ⊆ closure (c.target ∩ c.symm ⁻¹' good) := by
    have he : c.target ∩ c.symm ⁻¹' good =
        {z | z ∈ c.target ∩ c.symm ⁻¹' A ∧ Function.Injective (lowering (q ∘ c.symm) z)} := by
      ext z
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
      rw [← and_assoc]
      apply and_congr_right
      intro hz
      exact injective_differential_iff hz.1 (hq _ hz.2) (hh c z hz.1 hz.2)
    rw [he]
    exact (chart_immersion_iff hh).mp (hh.immersion ho hi) c
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨n,c,hc⟩ := hd x hx.1
    have hm : c x ∈ c.target ∩ c.symm ⁻¹' good :=
      ⟨c.map_source hc, show c.symm (c x) ∈ good by rwa [c.left_inv hc]⟩
    filter_upwards [(c.regAt hc).continuousAt.eventually ((localGood c).1.eventually_mem hm),
      c.eventually_left_inv hc] with y hy he
    exact he ▸ (show c.symm (c y) ∈ good from hy.2)
  · intro x hx
    obtain ⟨n,c,hc⟩ := hd x hx
    have hm : c x ∈ c.target ∩ c.symm ⁻¹' A :=
      ⟨c.map_source hc, show c.symm (c x) ∈ A by rwa [c.left_inv hc]⟩
    have hs : Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) :=
      (c.symm_regAt (c.map_source hc)).continuousAt
    rw [c.left_inv hc] at hs
    apply mem_closure_iff_frequently.mpr
    intro hbad
    apply mem_closure_iff_frequently.mp ((localGood c).2 hm)
    filter_upwards [hs.eventually hbad] with z hz h
    exact hz h.2

theorem differential_congr {r : X → Flag M} {x : X} (h : q =ᶠ[𝓝 x] r) :
    differential q x = differential r x := by
  have aux (B : Flag M) (e : q x = B) :
      differential q x = (graded B).comp (dHol' q e) := by subst B; rfl
  rw [aux _ h.eq_of_nhds, dHol'_congr h (e' := rfl)]
  rfl

end ImmersedPolarized
open ImmersedPolarized
attribute [local instance] ImmersedPatch.immersed FinitePatch.smT FinitePatch.sm
  FinitePatch.et FinitePatch.inc FinitePatch.onto FinitePatch.ne
variable {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
namespace ImmersedPatch
variable (I : ImmersedPatch J₀) {b : J₀.obj.ratPt}

/-- The polarized differential on quotient tangent vectors is obtained by
restricting the ambient differential along the actual immersion. -/
theorem differential_tangentLift (L : LiftGerm (Flag M) b) (x : I.patch.T.ratPt)
    (hx : (I.patch.v ≫ I.f).pt x ∈ L.dom) (u : Tg x) :
    differential L.extend ((I.patch.v ≫ I.f).pt x)
      (I.tangentLift x (dHol I.patch.g.pt x u)) =
    differential (L.extend ∘ (I.patch.v ≫ I.f).pt) x u := by
  rw [I.tangentLift_dHol_g, differential_comp (L.hol_extend hx) (I.holEmbedding.holAt x)]
  rfl

/-- Any local representative on the base that agrees on this étale sheet
has the same polarized differential, including at points of rank drop. -/
theorem differential_of_sheet (L : LiftGerm (Flag M) b) (x : I.patch.T.ratPt)
    (hx : (I.patch.v ≫ I.f).pt x ∈ L.dom) {q : I.patch.O.ratPt → Flag M}
    (hq : HolAt q (I.patch.g.pt x))
    (he : q ∘ I.patch.g.pt =ᶠ[𝓝 x] L.extend ∘ (I.patch.v ≫ I.f).pt) :
    differential q (I.patch.g.pt x) =
      (differential L.extend ((I.patch.v ≫ I.f).pt x)).comp (I.tangentLift x) := by
  apply LinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := (I.bijective_dHol_g x).2 w
  rw [LinearMap.comp_apply, I.differential_tangentLift L x hx,
    ← differential_congr he, differential_comp hq (I.holIsoAt_g x).holAt]
  rfl

/-- The polarised rank on the whole inverse image of a branchwise horizontal
lift domain is generically maximal on the actual quotient tangent space. -/
theorem polarized_tangentLift_open_dense (L : LiftGerm (Flag M) b) (hh : L.BranchHorizontal) :
    let j : I.patch.T.ratPt → J₀.obj.ratPt := (I.patch.v ≫ I.f).pt
    let A := j ⁻¹' L.dom
    let good := {x | x ∈ A ∧ Function.Injective
      ((differential L.extend (j x)).comp (I.tangentLift x))}
    IsOpen good ∧ A ⊆ closure good := by
  let j : I.patch.T.ratPt → J₀.obj.ratPt := (I.patch.v ≫ I.f).pt
  let A := j ⁻¹' L.dom
  have he : {x | x ∈ A ∧ Function.Injective
          ((differential L.extend (j x)).comp (I.tangentLift x))} =
      {x | x ∈ A ∧ Function.Injective (differential (L.extend ∘ j) x)} := by
    ext x
    apply and_congr_right
    intro hx
    rw [← Function.Injective.of_comp_iff'
      ((differential L.extend (j x)).comp (I.tangentLift x)) (I.bijective_dHol_g x)]
    exact iff_of_eq (congrArg Function.Injective (funext (I.differential_tangentLift L x hx)))
  dsimp only
  rw [he]
  apply differential_open_dense (L.isOpen.preimage I.holEmbedding.continuous)
  · intro x _
    exact ⟨_, (I.patch.T.π.smoothAt _).hasDim_an (x := x)⟩
  · intro x hx
    exact (L.hol_extend hx).comp (I.holEmbedding.holAt x)
  · intro n c z hz hx
    exact L.horizontal_plot_of_branches hh ((I.holEmbedding.holAt _).comp (c.symm_regAt hz)) hx
  · intro x hx
    have h := isolated_of_discrete_lift L.isOpen (L.discrete_restrict (Subset.refl _))
      (x := j x) hx
    filter_upwards [I.holEmbedding.continuous.continuousAt.eventually h] with y hy eq
    exact I.holEmbedding.injective (hy eq)

variable {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ b : J₀.obj.ratPt, LiftGerm (Flag M) b}
  (F : SelectedFrame G H L I.f I.patch)

/-- Over every quotient point, one can use an actual étale sheet of the
window, with its selected period representative. The equality of polarized
maps holds everywhere on the sheet. Injectivity is open and dense. -/
theorem exists_polarized_chart (y : I.patch.O.ratPt) :
    ∃ (i : I.J.obj.ratPt) (c : Chart I.patch.T.ratPt I.patch.O.ratPt),
      y ∈ c.target ∧ ⇑c = I.patch.g.pt ∧ c.source ⊆ I.patch.v.pt ⁻¹' F.A i ∧
      let q := F.q i ∘ I.patch.v.pt ∘ c.symm
      let good := {z | z ∈ c.target ∧ Function.Injective (differential q z)}
      (∀ z ∈ c.target, HolAt q z ∧ Quotient.mk _ (q z) = F.period z) ∧
      ChartHorizontal c.target q ∧
      (∀ x ∈ c.source, differential q (I.patch.g.pt x) =
        (differential (L (I.f.pt i)).extend ((I.patch.v ≫ I.f).pt x)).comp (I.tangentLift x)) ∧
      IsOpen good ∧ c.target ⊆ closure good := by
  obtain ⟨i,c,hy,hc,hs,hq,_,_⟩ := I.exists_period_chart F y
  let u : I.patch.O.ratPt → I.J.obj.ratPt := I.patch.v.pt ∘ c.symm
  have hm (z) (hz : z ∈ c.target) : u z ∈ F.A i := hs (c.map_target hz)
  have hu (z) (hz : z ∈ c.target) : HolIsoAt u z :=
    (I.patch.v.hom.holIsoAt_an I.patch.v.over _).comp (c.symm.holIsoAt hz)
  have hh : ChartHorizontal c.target (F.q i ∘ u) := by
    intro m d z hz ha
    have h : HolIsoAt (u ∘ d.symm) z := (hu _ ha).comp (d.symm.holIsoAt hz)
    obtain ⟨e,he,eq⟩ := h.exists_chart
    have hmem : e z ∈ F.A i := by rw [eq]; exact hm _ ha
    have hhor : Horizontal (fun w ↦ (F.q i (e w)).fil) z := F.horizontal i e.symm z he hmem
    rw [eq] at hhor
    exact hhor
  refine ⟨i,c,hy,hc,hs,hq,hh,?_,differential_open_dense c.open_target
    (fun z _ ↦ ⟨_, I.patch.O.π.hasDim_an z⟩) (fun z hz ↦ (hq z hz).1) hh ?_⟩
  · intro x hx
    have hj : I.patch.g.pt x ∈ c.target := hc ▸ c.map_source hx
    apply I.differential_of_sheet (L (I.f.pt i)) x (F.sub i (hs hx)) (hq _ hj).1
    filter_upwards [c.eventually_left_inv hx] with w hw
    change F.q i (I.patch.v.pt (c.symm (I.patch.g.pt w))) = _
    rw [← hc, hw, F.eq]
    rfl
  · intro z hz
    have h := isolated_of_discrete_lift (F.opened i) (F.discrete i) (hm _ hz)
    filter_upwards [(hu z hz).holAt.continuousAt.eventually h, c.eventually_right_inv hz]
      with w hw hw' eq
    have e : c.symm w = c.symm z := (I.patch.v.isEmbedding_pt _).injective (hw eq)
    exact hw'.symm.trans ((congrArg c e).trans (c.right_inv hz))

/-- Quotient points admitting an actual étale sheet with everywhere injective
polarized differential and the ambient comparison on the entire sheet. -/
def polarizedLocus : Set I.patch.O.ratPt :=
  {y | ∃ (i : I.J.obj.ratPt) (c : Chart I.patch.T.ratPt I.patch.O.ratPt),
    y ∈ c.target ∧ ⇑c = I.patch.g.pt ∧ c.source ⊆ I.patch.v.pt ⁻¹' F.A i ∧
    let q := F.q i ∘ I.patch.v.pt ∘ c.symm
    (∀ z ∈ c.target, HolAt q z ∧ Quotient.mk _ (q z) = F.period z ∧
      Function.Injective (differential q z)) ∧
    ChartHorizontal c.target q ∧
    ∀ x ∈ c.source, differential q (I.patch.g.pt x) =
      (differential (L (I.f.pt i)).extend ((I.patch.v ≫ I.f).pt x)).comp (I.tangentLift x)}

/-- The good sheets together cover an analytic open dense part of the base. -/
theorem polarizedLocus_open_dense :
    IsOpen (I.polarizedLocus F) ∧ Dense (I.polarizedLocus F) := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨i,c,hy,hc,hs,h⟩
    filter_upwards [c.open_target.eventually_mem hy] with z hz
    exact ⟨i,c,hz,hc,hs,h⟩
  · intro y
    obtain ⟨i,c,hy,hc,hs,hq,hh,he,ho,hd⟩ := I.exists_polarized_chart F y
    let q := F.q i ∘ I.patch.v.pt ∘ c.symm
    let good := {z | z ∈ c.target ∧ Function.Injective (differential q z)}
    let d := (c.symm.restr good).symm
    have htarget : d.target = c.target ∩ good := (c.symm.restr_source good).trans
      (congrArg (c.target ∩ ·) ho.interior_eq)
    have hsource : d.source ⊆ c.source := fun _ hx ↦ hx.1
    apply closure_mono (s := good) _ (hd hy)
    intro z hz
    refine ⟨i,d,htarget.symm ▸ (show z ∈ c.target ∩ good from ⟨hz.1,hz⟩),hc,
      hsource.trans hs,?_,?_,fun x hx ↦ he x (hsource hx)⟩
    · intro w hw
      rw [htarget] at hw
      exact ⟨(hq w hw.1).1,(hq w hw.1).2,hw.2.2⟩
    · intro n e w hw hm
      exact hh e w hw hm.1

end ImmersedPatch

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable (P : PolarizedCover J₀) (I : ImmersedPatch J₀)

/-- The chosen germs of the given polarized cover suffice, with no section
estimate or auxiliary frame supplied by the caller. -/
theorem exists_immersed_frames :
    letI := finiteDimensional_real P.b
    ∃ F : SelectedFrame P.Γ P.W (J₀.liftReduced P.selected) I.f I.patch,
      IsOpen (I.polarizedLocus F) ∧ Dense (I.polarizedLocus F) := by
  let := finiteDimensional_real P.b
  obtain ⟨F⟩ := I.frames (H := P.W) (J₀.germOrbits_liftReduced P.orbits)
    (holAt_subgroupAction P.b P.Q P.c P.form P.Γ P.pres)
    (J₀.branchHorizontal_liftReduced P.horizontal)
  exact ⟨F,I.polarizedLocus_open_dense F⟩

end PolarizedCover

namespace ImmersedPolarized
open Q478.Twelve.CentralPolarization
variable {X : Type} [TopologicalSpace X] [Plots X] {q : X → Flag M}
    {c : Chart X (Cn n)} {z : Cn n}

/-- A first jet of any lifting section computes the intrinsic differential
on the associated graded. -/
theorem differential_section (hz : z ∈ c.target) (hq : HolAt q (c.symm z))
    (hh : Horizontal (fun w ↦ (q (c.symm w)).fil) z)
    {p : ℤ} {s : Cn n → V} (hs : IsSection (fun w ↦ (q (c.symm w)).fil) z p s)
    (u : Cn n) :
    differential q (c.symm z) (dHol c.symm z ((tgModel z).symm u))
        ((q (c.symm z)).Q p (s z)) =
      (q (c.symm z)).Q (p-1) (fderiv ℂ s z u) := by
  rw [differential_chart hz hq hh]
  exact lowering_section (F := q ∘ c.symm) hh hs u

/-- Equality of kernels with the degree-zero commutator arrow on a chart,
including the rank-drop points and the full germ stabilizer. -/
theorem differential_centralArrow_ker (hz : z ∈ c.target) (hq : HolAt q (c.symm z))
    (hh : Horizontal (fun w ↦ ((q ∘ c.symm) w).fil) z)
    {K : Set (Module.End ℂ V)} (hk : K ⊆ germFixing M (fun w ↦ ((q ∘ c.symm) w).fil) z) :
    LinearMap.ker (centralArrow hh hk 0) =
      LinearMap.ker ((differential q (c.symm z)).comp
        ((dHol c.symm z).comp (tgModel z).symm.toLinearMap)) := by
  have h : (differential q (c.symm z)).comp
      ((dHol c.symm z).comp (tgModel z).symm.toLinearMap) = lowering (q ∘ c.symm) z :=
    LinearMap.ext (differential_chart hz hq hh)
  rw [h, centralArrow_ker, lowering_ker hh]

theorem injective_centralArrow_iff (hz : z ∈ c.target) (hq : HolAt q (c.symm z))
    (hh : Horizontal (fun w ↦ ((q ∘ c.symm) w).fil) z)
    {K : Set (Module.End ℂ V)} (hk : K ⊆ germFixing M (fun w ↦ ((q ∘ c.symm) w).fil) z) :
    Function.Injective (centralArrow hh hk 0) ↔ Function.Injective (differential q (c.symm z)) := by
  have test {U T : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]
      (a : Cn n →ₗ[ℂ] U →ₗ[ℂ] T) : Function.Injective a ↔ LinearMap.ker a = ⊥ :=
    LinearMap.ker_eq_bot.symm
  refine (test (U := ↥((Positive.HodgeAdapter.grading (q (c.symm z))).centralPiece K 0))
    (T := ↥((Positive.HodgeAdapter.grading (q (c.symm z))).centralPiece K (0-1)))
    (centralArrow hh hk 0)).trans ?_
  rw [injective_differential_iff hz hq hh, ← LinearMap.ker_eq_bot,
    centralArrow_ker, lowering_ker hh]

end ImmersedPolarized

namespace ImmersedPatch
variable (I : ImmersedPatch J₀)

/-- On the source of the actual immersion, a first jet of a lifting section
computes the ambient period differential restricted to the quotient tangent. -/
theorem polarized_tangentLift_section {b : J₀.obj.ratPt} (L : LiftGerm (Flag M) b)
    (hh : L.BranchHorizontal) {c : Chart I.patch.T.ratPt (Cn n)} {z : Cn n}
    (hz : z ∈ c.target) (hx : (I.patch.v ≫ I.f).pt (c.symm z) ∈ L.dom)
    {p : ℤ} {s : Cn n → V}
    (hs : IsSection (fun w ↦ (L.extend ((I.patch.v ≫ I.f).pt (c.symm w))).fil) z p s)
    (u : Cn n) :
    let x := c.symm z
    let a := (I.patch.v ≫ I.f).pt x
    let v := dHol c.symm z ((tgModel z).symm u)
    differential L.extend a (I.tangentLift x (dHol I.patch.g.pt x v))
      ((L.extend a).Q p (s z)) = (L.extend a).Q (p-1) (fderiv ℂ s z u) := by
  dsimp only
  rw [I.differential_tangentLift L _ hx]
  exact differential_section (q := L.extend ∘ (I.patch.v ≫ I.f).pt) hz
    ((L.hol_extend hx).comp (I.holEmbedding.holAt _))
    (L.horizontal_plot_of_branches hh ((I.holEmbedding.holAt _).comp (c.symm_regAt hz)) hx) hs u

end ImmersedPatch
end Positive.Active

#print axioms Positive.Active.ImmersedPolarized.graded_dHol
#print axioms Positive.Active.ImmersedPolarized.differential_centralArrow_ker
#print axioms Positive.Active.ImmersedPolarized.injective_centralArrow_iff
#print axioms Positive.Active.ImmersedPatch.polarized_tangentLift_section
#print axioms Positive.Active.ImmersedPatch.polarized_tangentLift_open_dense
#print axioms Positive.Active.ImmersedPatch.exists_polarized_chart
#print axioms Positive.Active.PolarizedCover.exists_immersed_frames
