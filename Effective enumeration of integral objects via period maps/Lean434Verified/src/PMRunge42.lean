import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.ModSh.TopAlgebra
import OAI.NumberTheory.Transcendence.Geo.QC.AcyclicPD
import OAI.NumberTheory.Transcendence.Geo.QC.Runge
import OAI.NumberTheory.Transcendence.Geo.QC.Disk

/-! # Local vanishing for finite locally free holomorphic sheaves

The frame need only exist over the chart source: it is a morphism after
restriction to the open set, not necessarily on the ambient space.
We construct an acyclic basis and finite subordinate refinements, and lift
Godement 1-cocycles linearly on each chart. Nothing is asserted about
vanishing on intersections, continuity of a splitting, or global finiteness.
-/

noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter Topology TopologicalSpace
set_option autoImplicit false
namespace Positive.Runge42

variable {X : Type} [TopologicalSpace X]

/-- Finite free sheaves are acyclic wherever the coefficient sheaf is. -/
theorem acyclicOn_free {R : RingSh.{0,0} (TopSite X)} {U : Opens X}
    (J : Type) [Finite J] (h : R.self.AcyclicOn ((TopSite X).yon U)) :
    (R.free J).AcyclicOn ((TopSite X).yon U) := by
  let D := fun _ : J => R.self
  let u : (R.free J).Hom (ModSh.pi D) := {
    stalk := fun x => (Finsupp.linearEquivFunOnFinite (R x) (R x) J).toLinearMap
    good := Sheets.map_iff_regAt.mpr fun _ _ hs =>
      ModSh.regAt_pi_iff.mpr (RingSh.free_regAt_iff_of_finite.mp hs) }
  exact (ModSh.acyclicOn_iff_of_bijective u (fun x _ =>
    (Finsupp.linearEquivFunOnFinite (R x) (R x) J).bijective)).mpr
      (ModSh.acyclicOn_pi D (fun _ => h))

/-- Transfer acyclicity through a frame defined only on the open set in question. -/
theorem acyclicOn_of_freeOn {R : RingSh.{0,0} (TopSite X)} {U : Opens X}
    {M : ModSh R} {J : Type} [Finite J] (hf : M.FreeOn U J)
    (h : R.self.AcyclicOn ((TopSite X).yon U)) : M.AcyclicOn ((TopSite X).yon U) := by
  obtain ⟨f, hreg, hbij⟩ := hf
  apply (M.acyclicOn_iff_onSet U).mpr
  exact (ModSh.acyclic_iff_of_bijective hreg.onSet (fun x => hbij x x.property)).mp
    (((R.free J).acyclicOn_iff_onSet U).mp (acyclicOn_free J h))

variable [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}

/-- OAI's analytic Runge vanishing, now for a trivialized vector bundle of
arbitrary finite rank (including zero), with no global triviality assumption. -/
theorem acyclicOn_runge {ι J : Type} [Fintype ι] [Finite J]
    (e : Chart X (ι → ℂ)) (r : RungeExhaustion e.target) (hf : M.FreeOn e.source J) :
    M.AcyclicOn ((TopSite X).yon e.openSource) :=
  acyclicOn_of_freeOn hf (HolSheaf.acyclicOn_runge e r)

/-- A sup-norm ball centered at zero is a product of disks; no Runge
approximation hypothesis is needed. This includes `ι = Empty`. -/
theorem hasRunge_ball (ι : Type) [Fintype ι] {r : ℝ} (hr : 0 < r) :
    Nonempty (RungeExhaustion (Metric.ball (0 : ι → ℂ) r)) := by
  let b : QC.Laurent.Box ι := {
    ax := fun _ => Metric.ball 0 r
    isOpen_ax := fun _ => Metric.isOpen_ball
    preconnected := fun _ => (convex_ball _ _).isPreconnected
    radial := fun _ _ _ h e => mem_ball_zero_iff.mpr (e ▸ mem_ball_zero_iff.mp h)
    refPt := fun _ => ((r/2 : ℝ) : ℂ)
    ref_mem := fun _ => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    ref_ne := fun _ => Complex.ofReal_ne_zero.mpr (half_pos hr).ne' }
  have he : Metric.ball (0 : ι → ℂ) r = b.domain := by
    ext z
    exact dist_pi_lt_iff hr
  rw [he]
  exact b.hasRunge

/-- At a manifold point, an arbitrary neighborhood contains a centered chart
whose image is a polydisk admitting an actual Runge exhaustion. -/
theorem exists_runge_chart {n : ℕ} {x : X} {W : Set X} (hd : HasDim x n)
    (hW : W ∈ 𝓝 x) : ∃ e : Chart X (Cn n), x ∈ e.source ∧ e.source ⊆ W ∧
      e x = 0 ∧ (∃ r : ℝ, 0 < r ∧ e.target = Metric.ball 0 r) ∧
      Nonempty (RungeExhaustion e.target) := by
  obtain ⟨a, ha⟩ := hd
  let t : Chart (Cn n) (Cn n) := RegChart.ofHomeomorph (Homeomorph.subRight (a x))
    (fun _ => regAt_id.sub regAt_const) (fun _ => regAt_id.add regAt_const)
  let c := (a.restr W).trans t
  have hx : x ∈ c.source := by
    rw [RegChart.trans_source, RegChart.restr_source]
    exact ⟨⟨ha, mem_interior_iff_mem_nhds.mpr hW⟩, mem_univ _⟩
  have hz : c x = 0 := sub_self (a x)
  have h0 : (0 : Cn n) ∈ c.target := hz ▸ c.map_source hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds h0)
  let e := (c.symm.restr (Metric.ball 0 r)).symm
  have ht : e.target = Metric.ball 0 r := by
    rw [RegChart.symm_target, RegChart.restr_source, RegChart.symm_source,
      Metric.isOpen_ball.interior_eq, inter_eq_self_of_subset_right hsub]
  refine ⟨e, ?_, ?_, hz, ⟨r, hr, ht⟩, ht.symm ▸ hasRunge_ball (Fin n) hr⟩
  · rw [RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
      RegChart.symm_symm, Metric.isOpen_ball.interior_eq]
    exact ⟨hx, show c x ∈ Metric.ball 0 r by rw [hz]; exact Metric.mem_ball_self hr⟩
  · rw [RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
      RegChart.trans_source, RegChart.restr_source]
    exact fun _ hy => interior_subset hy.1.1.2

/-- A finite locally free stalk neighborhood, not a chosen global model,
produces a basis of acyclic trivializing opens at each manifold point. -/
theorem exists_acyclicOn {n : ℕ} {x : X} {W : Set X} (hd : HasDim x n)
    (hf : M.VBAt x) (hW : W ∈ 𝓝 x) :
    ∃ e : Chart X (Cn n), x ∈ e.source ∧ e.source ⊆ W ∧
      Nonempty (RungeExhaustion e.target) ∧ (∃ J : Type, Finite J ∧ M.FreeOn e.source J) ∧
      M.AcyclicOn ((TopSite X).yon e.openSource) := by
  obtain ⟨J, hJ, V, hV, hfree⟩ := hf
  obtain ⟨e, hx, he, _, _, ⟨r⟩⟩ := exists_runge_chart hd (inter_mem hW hV)
  have hf' := hfree.mono (he.trans inter_subset_right)
  exact ⟨e, hx, he.trans inter_subset_left, ⟨r⟩, ⟨J, hJ, hf'⟩, acyclicOn_runge e r hf'⟩

/-- Compactness gives a finite refinement subordinate to *any* prescribed open
cover. The chart and the frame can vary with the index, but the cover is fixed
before a cohomology class is chosen. No separation axiom is required here. -/
theorem exists_acyclic_refinement [CManifold X] [CompactSpace X] (hf : M.VB)
    {κ : Type*} (V : κ → Opens X) (hv : (⨆ i, V i) = ⊤) :
    ∃ (N : ℕ) (U : Fin N → Opens X) (f : Fin N → κ), (⨆ i, U i) = ⊤ ∧
      ∀ i, U i ≤ V (f i) ∧
        (∃ d : ℕ, ∃ e : Chart X (Cn d), e.openSource = U i ∧ Nonempty (RungeExhaustion e.target)) ∧
        (∃ J : Type, Finite J ∧ M.FreeOn (U i) J) ∧ M.AcyclicOn ((TopSite X).yon (U i)) := by
  classical
  have aux (x : X) : ∃ (k : κ) (U : Opens X), x ∈ U ∧ U ≤ V k ∧
      (∃ d : ℕ, ∃ e : Chart X (Cn d), e.openSource = U ∧ Nonempty (RungeExhaustion e.target)) ∧
      (∃ J : Type, Finite J ∧ M.FreeOn U J) ∧ M.AcyclicOn ((TopSite X).yon U) := by
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, V i by rw [hv]; trivial)
    obtain ⟨e, hx, he, hr, hfr, ha⟩ :=
      exists_acyclicOn (hasDim_cdim x) (hf x) ((V k).isOpen.mem_nhds hk)
    exact ⟨k, e.openSource, hx, he, ⟨_, e, rfl, hr⟩, hfr, ha⟩
  choose f U hu using aux
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x, (hu x).1⟩)
  let a : Fin s.card → X := fun i => s.equivFin.symm i
  refine ⟨s.card, U ∘ a, f ∘ a, top_unique ?_, fun i => (hu (a i)).2⟩
  intro x _
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact Opens.mem_iSup.mpr ⟨s.equivFin ⟨y, hy⟩, by simpa [a] using hx⟩

section Primitives
variable {S : Site} (A : AbSh S) [A.Scalar ℂ] (U : Sh S)

/-- The Godement differential with its natural complex linear structure. -/
def differential (n : ℕ) : A.Cell U n →ₗ[ℂ] A.Cell U (n+1) where
  __ := A.δ U n
  map_smul' r s := AbSh.δ_smul U n r s

/-- On an acyclic open, the choice of a primitive can be taken complex linear
in the 1-cocycle. This algebraic splitting makes no continuity claim. -/
theorem exists_linearPrimitive (ha : A.AcyclicOn U) :
    ∃ L : (differential A U 1).ker →ₗ[ℂ] A.Cell U 0,
      ∀ z, A.δ U 0 (L z) = z.val := by
  let p := LinearMap.codRestrict (differential A U 1).ker (differential A U 0)
    (fun s => LinearMap.mem_ker.mpr (A.δ_δ U 0 s))
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨s, hs⟩ := (ha.exactOn 0 z.val).mp (LinearMap.mem_ker.mp z.property)
    exact ⟨s, Subtype.ext hs⟩
  obtain ⟨L, hL⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  exact ⟨L, fun z => congrArg Subtype.val (DFunLike.congr_fun hL z)⟩

end Primitives

/-- Specialization of the splitting to the actual `HolSheaf` scalar action. -/
theorem exists_linearPrimitive_runge {ι J : Type} [Fintype ι] [Finite J]
    (e : Chart X (ι → ℂ)) (r : RungeExhaustion e.target) (hf : M.FreeOn e.source J) :
    letI := M.scalar (HolSheaf X).holScalar
    let U := (TopSite X).yon e.openSource
    ∃ L : (differential M.ab U 1).ker →ₗ[ℂ] M.ab.Cell U 0,
      ∀ z, M.ab.δ U 0 (L z) = z.val := by
  let _ := M.scalar (HolSheaf X).holScalar
  exact exists_linearPrimitive M.ab _ (acyclicOn_runge e r hf)

end Positive.Runge42
