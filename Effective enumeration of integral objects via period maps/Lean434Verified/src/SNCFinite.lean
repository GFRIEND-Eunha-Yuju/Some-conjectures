import SNCMeridians

/-!
# Finiteness for the slices used by the local system

Keep the central normal germ when choosing a slice of a projected arc.
The index of based tuples stays small even as the domain of the arc varies.
The interface for an already selected slice allows its own branch ordering.
-/

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData

namespace Positive.PathGeneration.LocalSystem
open TransverseOrders OrderComparison
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {O Y Z : SchFT ℂ} {j : O ⟶ Y} {μ : Z ⟶ Y} {ι : Type}
    {D : ι → Y.X.IdealSheafData} {n : ℕ}

/-- The complex point underlying the centre of a projected arc. -/
def arcCentre {E : Set Y.X} (b : Arc μ E) : Y.ratPt :=
  ⟨μ.hom.pt (b.p 0), (μ.pt_over _).trans b.basePoint.self_of_nhds⟩

/-- The same inverse chart supplies both the arc projection and a genuine
normal germ on the entire central disc, in the prescribed ordering. -/
theorem exists_normalSlice [IsOpenImmersion j.hom] (b : Arc μ (Set.range j.hom)ᶜ)
    (hs : Y.π.SNCAt b.center D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active b.center D) :
    ∃ F : Active.Slice j D b n,
      Nonempty (NormalGerm j D (arcCentre b) (fun i => (a i).val) F.χ) := by
  obtain ⟨r,hr,her⟩ := b.projected_germ
  let x := arcCentre b
  have hrx : r 0 = x := Subtype.ext her.self_of_nhds
  obtain ⟨w,d,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates x hs he a
  have h0 : r 0 ∈ e.source := hrx.symm ▸ hx
  have hz0 : (e (r 0)).1 = 0 := by rw [hrx, hz]
  obtain ⟨R,χ,hR,hχ,hinv⟩ := Arc.snc_slice j rfl hr e h0 hz0 hcomp
  have hG := normalGerm_of_inverse (j := j) (D := D) (y := x) (l := fun i => (a i).val)
    (χ := χ) w e hx hz hw heq hR (fun p hp => by simpa only [hrx] using (hinv (0,p) hp).1)
  let τ : Fin n ↪ ι := ⟨fun i => (a i).val, fun _ _ h => a.injective (Subtype.ext h)⟩
  refine ⟨⟨R,fun i => b.coord (w i),χ,hR,fun i => b.analytic_coord (hw i).1,
    fun i => (heq x i).symm.trans (congrFun hz i),
    ⟨τ,w,fun i => ⟨(hw i).1,(hw i).2,EventuallyEq.rfl⟩⟩,hχ,?_⟩,hG⟩
  have hclosed := j.hom.isOpenEmbedding.isOpen_range.isClosed_compl.preimage μ.hom.continuous
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(e (r z)).1‖ < R :=
    ((e.regAt h0).comp hr).fst.continuousAt.norm.eventually
      (gt_mem_nhds (by simpa only [Function.comp_apply, hz0, norm_zero] using hR))
  have hrad : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 R := Metric.ball_mem_nhds _ hR
  have hsrc := hr.continuousAt.tendsto.eventually (e.open_source.eventually_mem h0)
  filter_upwards [b.avoids hclosed, her.filter_mono nhdsWithin_le_nhds,
    hsmall.filter_mono nhdsWithin_le_nhds, hrad.filter_mono nhdsWithin_le_nhds,
    hsrc.filter_mono nhdsWithin_le_nhds] with z hout hez hs' hz' hsz
  have hn := (hcomp (r z) hsz).mp (by rw [hez]; exact hout)
  have hcoord : (fun i => b.coord (w i) z) = (e (r z)).1 := by
    funext i
    rw [heq, hez]
    rfl
  rw [hcoord]
  have hdom : (z, (e (r z)).1) ∈ domain n R :=
    ⟨mem_ball_zero_iff.mp hz', fun i => ⟨hn i, (pi_norm_lt_iff (x := (e (r z)).1) hR).mp hs' i⟩⟩
  have hin : j.pt (χ (z, (e (r z)).1)) = e.symm (e (r z)) := (hinv _ hdom).1
  rw [hin, e.left_inv hsz, hez]

/-- Tuples with the slice selector explicit. At `Active.slice hs he` this is
`Tuples hs he b₀` by definition. -/
abbrev SliceTuples (j : O ⟶ Y) (D : ι → Y.X.IdealSheafData) (b₀ : O.ratPt)
    (F : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y} (b : Arc μ (Set.range j.hom)ᶜ) {n : ℕ},
      (Fin n ≃ Scheme.Hom.active b.center D) → Active.Slice j D b n) :=
  {d : Σ n : ℕ, Fin n → FundamentalGroup O.ratPt b₀ //
    ∃ (Z : SchFT ℂ) (μ : Z ⟶ Y) (b : Arc μ (Set.range j.hom)ᶜ)
      (e : Fin d.1 ≃ Scheme.Hom.active b.center D),
      let f := F b e
      ∃ (v : ℂ × (Fin d.1 → ℂ)) (hv : v ∈ domain d.1 f.R)
        (r : Path b₀ (normalTorus f.cont hv 1)), d.2 = basedAxes (normalTorus f.cont hv) r}

variable [IsOpenImmersion j.hom] (hs : Y.π.SNC D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)

include hs he in
/-- A central normal germ suffices for each selected slice. Its ordering may
be different from the enumeration used to request that slice. -/
theorem classes_of_normal_slices (b₀ : O.ratPt)
    (F : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y} (b : Arc μ (Set.range j.hom)ᶜ) {n : ℕ},
      (Fin n ≃ Scheme.Hom.active b.center D) → Active.Slice j D b n)
    (hG : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y} (b : Arc μ (Set.range j.hom)ᶜ)
      {n : ℕ} (e : Fin n ≃ Scheme.Hom.active b.center D),
      ∃ a : Fin n ≃ Scheme.Hom.active b.center D,
        Nonempty (NormalGerm j D (arcCentre b) (fun i => (a i).val) (F b e).χ))
    (m : ℕ) : (classes (fun d : SliceTuples j D b₀ F => d.val.2) m).Finite := by
  refine classes_snc hs he (fun d => ?_) m
  obtain ⟨Z,μ,b,e,v,hv,p,hp⟩ := d.property
  obtain ⟨a,hg⟩ := hG b e
  let f := F b e
  exact ⟨arcCentre b,a,normalTorus f.cont hv,⟨f.χ,f.R,f.cont,v,hv,hg,rfl⟩,p,hp⟩

/-- Choose the slice together with the full germ, before forming any tuple. -/
def normalSlice {Z : SchFT ℂ} {μ : Z ⟶ Y} (b : Arc μ (Set.range j.hom)ᶜ)
    {n : ℕ} (a : Fin n ≃ Scheme.Hom.active b.center D) :
    Active.Slice j D b n := (exists_normalSlice b (hs.sncAt _) he a).choose

/-- The selected chart retains the germ with precisely the requested ordering. -/
theorem normalSlice_germ (b : Arc μ (Set.range j.hom)ᶜ)
    (a : Fin n ≃ Scheme.Hom.active b.center D) :
    Nonempty (NormalGerm j D (arcCentre b) (fun i => (a i).val) (normalSlice hs he b a).χ) :=
  (exists_normalSlice b (hs.sncAt _) he a).choose_spec

/-- Finiteness for the genuine inverse-chart selector, with no further
hypotheses on the arcs, paths or their monodromy. -/
theorem classes_normalSlice (b₀ : O.ratPt) (m : ℕ) :
    (classes (fun d : SliceTuples j D b₀ (normalSlice hs he) => d.val.2) m).Finite :=
  classes_of_normal_slices hs he b₀ (normalSlice hs he)
    (fun {_} {_} b {_} e => ⟨e,normalSlice_germ hs he b e⟩) m

/-- Exact finiteness input of `ret_markings` for the original `Tuples`.
Only the central germ of the already chosen slice remains to be supplied. -/
theorem classes_tuples_of_normalGerm (b₀ : O.ratPt)
    (hG : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y} (b : Arc μ (Set.range j.hom)ᶜ)
      {n : ℕ} (e : Fin n ≃ Scheme.Hom.active b.center D),
      ∃ a : Fin n ≃ Scheme.Hom.active b.center D,
        Nonempty (NormalGerm j D (arcCentre b) (fun i => (a i).val) (Active.slice hs he b e).χ))
    (m : ℕ) : (classes (fun d : Tuples hs he b₀ => d.val.2) m).Finite :=
  classes_of_normal_slices hs he b₀ (Active.slice hs he) hG m

#print axioms basedAxes_change_chart
#print axioms classes_snc
#print axioms exists_normalSlice
#print axioms classes_normalSlice
#print axioms classes_tuples_of_normalGerm
end
end Positive.PathGeneration.LocalSystem
