import GenusFreeCross40
import DengRoundedGrowth

/-! # Local freeness from a finite frame on the full complement

The frame need not consist of boundary words. Its values and liftability are
only tested off the full divisor, so representatives need not extend as written
across omitted axes. The forward and inverse estimates refer to the same
frame, but the former uses the active equation and the latter the full one.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
open Higgs.Plucker Deng.GradeDet
set_option autoImplicit false
set_option maxRecDepth 4096

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
variable (x : D.Z.ratPt) (W : Set D.Z.ratPt) (n : ℕ) (d : ℤ)
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "Δₐ" => D.boundary.divisor
local notation "incₐ" => onActive D W
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "E₁" => chartSpace G b F.A F.q F.i₀
local notation "E₊" => Flat (sizeAt n (w₊) (u₊)) E₁
local notation "Cᵈ" => r.degreeReadings h D n d W

open private punctured_near punctured_locally remove_coordinate radius_near from DengFilteredBoundaryBasis

/-- A liftable column on the full complement gives a weight-zero germ precisely
when it has slow growth for the active radius at every nearby centre. To remove
omitted components, compare the equations on the *same* full-complement filter. -/
theorem anyFrame_weight_extension_iff (hw : IsOpen W) (s : OffOn Δₐ W → E₊)
    (hl : ∀ᶠ q in punctOn Δ x W, (Cᵈ).LiftAt s (incₐ q)) :
    (∃ t, (Cᵈ).Weight t x ∧ ∀ᶠ q in punctOn Δ x W, t (incₐ q) = s (incₐ q)) ↔
      ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (s (incₐ q))‖) := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact (r.degreeReadings_weight_dense_iff h D x W n d hw ht.1 he).mp ht
  intro hf
  have hfull : ∀ᶠ z in 𝓝 x, ∀ a : Equation Δ z, Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
      (fun q ↦ ‖(Cᵈ).metric (incₐ q) (s (incₐ q))‖) := by
    filter_upwards [hf] with z hz a
    obtain ⟨c⟩ := equation_exists D.active_snc.isCartier z
    obtain ⟨K,hK,hc⟩ := c.extra_bound a D.active_subset_w
    refine (hz c).pullback_dvd tendsto_id hK (N := 1) one_pos
      (((punct_val Δ z).comp (punctOn_val Δ z W)).eventually (a.pos D.snc_w_compl.isClosed)) ?_
    filter_upwards [((punct_nhds Δ z).comp (punctOn_val Δ z W)).eventually hc] with q hq
    rw [pow_one]; exact hq
  obtain ⟨t,ht,he,-⟩ := r.degreeReadings_remove_omitted h D x W n d hw s hl hfull
  exact ⟨t,(r.degreeReadings_weight_dense_iff h D x W n d hw ht he).mpr hf,he⟩

variable {κ : Type}

/-- Multiplying each column by its own Laurent monomial preserves the exact
basis-and-lift hypothesis used below. Integer orders may be negative, since the
axes need only be nonzero off the full divisor. No growth bound is transported. -/
theorem anyFrame_adjust_liftAt_basis (cols : κ → OffOn Δₐ W → E₊)
    (hbasis : ∀ᶠ q in punctOn Δ x W, ∃ B : Basis κ ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = cols j (incₐ q) ∧ (Cᵈ).LiftAt (cols j) (incₐ q))
    {ι : Type} [Fintype ι] (φ : OffOn Δₐ W → ι → ℂ) (m : κ → ι → ℤ)
    (hφ : ∀ᶠ q in punctOn Δ x W, HolAt φ (incₐ q) ∧ ∀ i, φ (incₐ q) i ≠ 0) :
    let v := fun j p ↦ RoundGauge.adjust (m j) (φ p) • cols j p
    ∀ᶠ q in punctOn Δ x W, ∃ B : Basis κ ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = v j (incₐ q) ∧ (Cᵈ).LiftAt (v j) (incₐ q) := by
  let g := fun j p ↦ RoundGauge.adjust (m j) (φ p)
  filter_upwards [hbasis,hφ] with q hq hφq
  obtain ⟨B,hB⟩ := hq
  have hu : ∀ j, IsUnit (g j (incₐ q)) := fun j ↦
    isUnit_iff_ne_zero.mpr (RoundGauge.adjust_ne hφq.2 (m j))
  refine ⟨B.isUnitSMul (w := fun j ↦ g j (incₐ q)) hu,fun j ↦ ⟨?_,?_⟩⟩
  · rw [Basis.isUnitSMul_apply]
    exact congrArg (fun u : E₊ ↦ g j (incₐ q) • u) (hB j).1
  · intro i hi
    obtain ⟨s,hs,he⟩ := (hB j).2 i hi
    refine ⟨fun p ↦ g j p • s p,fun l ↦ ?_,?_⟩
    · simp only [map_smul,smul_eq_mul]
      exact (RoundGauge.hol_adjust hφq.1 hφq.2 (m j)).mul (hs l)
    filter_upwards [he] with p hp hp'
    refine ⟨Submodule.smul_mem _ _ (hp hp').1,?_⟩
    rw [map_smul,map_smul,(hp hp').2]

variable [Fintype κ]

/-- Holomorphic coordinates for every liftable germ in an arbitrary finite frame.
The two divisor germs are compared only at points off the full divisor. -/
theorem anyFrame_coordinates_arbitrary (cols : κ → OffOn Δₐ W → E₊)
    (hbasis : ∀ᶠ q in punctOn Δ x W, ∃ B : Basis κ ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = cols j (incₐ q) ∧ (Cᵈ).LiftAt (cols j) (incₐ q)) :
    ∀ᶠ z in 𝓝 x, ∀ s : OffOn Δₐ W → E₊, (∀ᶠ p in punctOn Δₐ z W, (Cᵈ).LiftAt s p) →
      ∃ t : κ → OffOn Δ W → ℂ, ∀ᶠ q in punctOn Δ z W,
        (∀ i, HolAt (t i) q) ∧ ∑ i, t i q • cols i (incₐ q) = s (incₐ q) := by
  filter_upwards [punctured_near hbasis] with z hb s hs
  have hl : ∀ᶠ q in punctOn Δ z W, ∃ t : κ → OffOn Δ W → ℂ,
      (∀ i, HolAt (t i) q) ∧ ∀ᶠ u in 𝓝 q, ∑ i, t i u • cols i (incₐ u) = s (incₐ u) := by
    filter_upwards [punctured_locally hb,(punctOn_forget D.active_subset_w z W).eventually
      (punctured_locally hs)] with q hq hsq
    have eg : Δₐ =ᶠ[𝓝 q.val.val.val.support] Δ := by
      apply eventuallyEqSet_iff.mpr
      filter_upwards [D.snc_w_compl.isClosed.isOpen_compl.eventually_mem q.val.property] with y hy
      exact ⟨fun h ↦ D.active_subset_w h,fun h ↦ (hy h).elim⟩
    have hv : ∀ᶠ p in 𝓝 (incₐ q), ∃ B : Basis κ ℂ ((Cᵈ).valueSpace p),
        ∀ i, (B i).val = cols i p ∧ (Cᵈ).LiftAt (cols i) p := by
      rw [← FilteredReadings.punctOn_eq_nhds_off]
      apply punctOn_of_germ_eq D.active_subset_w (x := q.val.val) eg
      rw [FilteredReadings.punctOn_eq_nhds_off]; exact hq
    obtain ⟨m,A,L,hAL⟩ := r.degreeReadings_chart h D n d (incₐ q)
    have hj : ∀ᶠ p in 𝓝 (incₐ q), Function.Bijective ((A p).domRestrict ((Cᵈ).valueSpace p)) := by
      filter_upwards [hAL] with p hp
      constructor
      · intro u v heq
        apply Subtype.ext
        exact (hp.2.1 _ u.property).symm.trans
          ((congrArg (L p) heq).trans (hp.2.1 _ v.property))
      · intro u
        have hu : L p u ∈ (Cᵈ).valueSpace p := hp.2.2.1 ▸ LinearMap.mem_range_self _ _
        exact ⟨⟨L p u,hu⟩,hp.1 u⟩
    obtain ⟨w,hw,he⟩ := FilteredReadings.expansion_in_liftable_basis (C := Cᵈ) (v := cols)
      A hj (hAL.mono fun _ h' s' hs' ↦ ((h'.2.2.2.1 s').mp hs').2) hv s hsq
    exact ⟨fun i ↦ w i ∘ incₐ,fun i ↦ (hw i).comp (OffOn.hol_forget D.active_subset_w q),
      (OffOn.hol_forget D.active_subset_w q).continuousAt.eventually he⟩
  obtain ⟨t,ht⟩ := Filter.skolem.mp hl
  refine ⟨fun i q ↦ t q i q,?_⟩
  filter_upwards [punctured_locally (hb.and ht)] with q hq
  obtain ⟨hh,he⟩ := hq.self_of_nhds.2
  refine ⟨fun i ↦ (hh i).congr ?_,he.self_of_nhds⟩
  filter_upwards [hq,he] with u hu heu
  obtain ⟨B,hB⟩ := hu.1
  have hi : LinearIndependent ℂ (fun j ↦ cols j (incₐ u)) := by
    rw [show (fun j ↦ cols j (incₐ u)) = (fun j ↦ (B j).val) from funext fun j ↦ (hB j).1.symm]
    exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  exact Fintype.linearIndependent_iffₛ.mp hi (fun i ↦ t q i u) (fun i ↦ t u i u)
    (heu.trans hu.2.2.self_of_nhds.symm) i

/-- Recover all coefficients in the ambient local ring using an inverse
estimate with the FULL radius. Only the *forward* test for the generators
uses the active radius; no lower bound on the omitted axes is needed. -/
theorem anyFrame_free_dense (cols : κ → OffOn Δₐ W → E₊)
    (hw : IsOpen W) (hx : x ∈ W)
    (hbasis : ∀ᶠ q in punctOn Δ x W, ∃ B : Basis κ ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = cols j (incₐ q) ∧ (Cᵈ).LiftAt (cols j) (incₐ q))
    (hf : ∀ j : κ, ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z,
      Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (cols j (incₐ q))‖))
    (a : Equation Δ x) {α B : ℝ} (hα : α < 1) (hB : 0 < B)
    (hi : ∀ᶠ q in punctOn Δ x W, ∀ u : κ → ℂ,
      ‖u‖ ≤ B * a.radius q.val.val ^ (-α) * ‖∑ j, u j • (Cᵈ).metric (incₐ q) (cols j (incₐ q))‖) :
    (Cᵈ).toMod.FreeAt x κ := by
  have hl (j : κ) : ∀ᶠ q in punctOn Δ x W, (Cᵈ).LiftAt (cols j) (incₐ q) := by
    filter_upwards [hbasis] with q hq
    obtain ⟨_,hB⟩ := hq
    exact (hB j).2
  choose v hv he using fun j ↦
    (r.anyFrame_weight_extension_iff h D x W n d hw (cols j) (hl j)).mpr (hf j)
  refine ModSh.freeAt_iff_basis.mpr ⟨fun i ↦ (Cᵈ).sectionOf (v i),fun i ↦ (hv i).regAt_sectionOf,?_⟩
  filter_upwards [hw.mem_nhds hx,eventually_all.mpr fun i ↦ (hv i).eventually,
    punctured_near (eventually_all.mpr he),punctured_near hi,radius_near a,
    r.anyFrame_coordinates_arbitrary h D x W n d cols hbasis] with z hz hvz hez hiz haz hcz
  obtain ⟨a',ha'⟩ := haz
  let w := fun i ↦ (Cᵈ).sectionOf (v i) z
  have hi' : ∀ᶠ q in punctOn Δ z W, ∀ u : κ → ℂ,
      ‖u‖ ≤ B * a'.radius q.val.val ^ (-α) * ‖(Cᵈ).metric (incₐ q) (∑ j, u j • cols j (incₐ q))‖ := by
    simp only [ha',map_sum,map_smul]; exact hiz
  have hlin : LinearIndependent (HolOs z) w := by
    refine Fintype.linearIndependent_iffₛ.mpr fun u t eq i ↦ ?_
    have h' := congrArg Subtype.val eq
    dsimp only [w] at h'
    rw [FilteredReadings.sectionOf_sum_val hvz,FilteredReadings.sectionOf_sum_val hvz] at h'
    have hli : ∀ᶠ q in punctOn Δ z W, LinearIndependent ℂ (fun j ↦ v j (incₐ q)) := by
      filter_upwards [hi',hez] with q hq heq
      refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
      have hq' := hq c
      simp only [heq] at hc
      rw [hc,map_zero,norm_zero,mul_zero] at hq'
      exact congrFun (norm_le_zero_iff.mp hq') j
    exact congrFun (FilteredReadings.boundary_coefficients_eq D.snc_w_compl hw hz
      (v := fun i q ↦ v i (incₐ q)) hli (u := u) (w := t)
      ((punctOn_forget D.active_subset_w z W).eventually (Germ.coe_eq.mp h'))) i
  have hspan : ⊤ ≤ Submodule.span (HolOs z) (Set.range w) := by
    intro g _
    obtain ⟨s,hs,hg⟩ := g.property
    obtain ⟨t,ht⟩ := hcz s hs.1
    obtain ⟨b⟩ := equation_exists D.active_snc.isCartier z
    have hm := (hs.2.self_of_nhds b).extra D.active_subset_w D.snc_w_compl.isClosed b a'
    have ht' (i : κ) : ∃ u : HolOs z, ∀ᶠ q in punctOn Δ z W, u.rep q.val.val = t i q := by
      refine (remove_coordinate D.snc_w_compl hw hz a' (t := t i)
        (R := fun q ↦ B * a'.radius q.val.val ^ (-α)) (ht.mono fun _ h ↦ h.1 i) hm
        (fun _ ↦ norm_nonneg _) ?_ ⟨α,B,hα,hB,Eventually.of_forall fun _ ↦ le_rfl⟩).exists
      filter_upwards [ht,hi'] with q hq hq'
      have hbound := (norm_le_pi_norm (fun j ↦ t j q) i).trans (hq' (fun j ↦ t j q))
      rw [hq.2] at hbound; exact hbound
    choose u hu using ht'
    apply (Submodule.mem_span_range_iff_exists_fun (HolOs z)).mpr
    refine ⟨u,Subtype.ext ((FilteredReadings.sectionOf_sum_val hvz u).trans (Eq.trans ?_ hg))⟩
    have hs' : (Cᵈ).Weight (fun p ↦ ∑ i, (u i).rep p.val.val • v i p) z := by
      apply FilteredReadings.mem_stalk_iff.mp
      rw [← FilteredReadings.sectionOf_sum_val hvz u]
      exact Subtype.property _
    apply Germ.coe_eq.mpr
    refine r.degreeReadings_eq_of_full h D z W n d hw hs'.1 hs.1 ?_
    filter_upwards [ht,hez,eventually_all.mpr hu] with q hq heq huq
    change ∑ i, (u i).rep q.val.val • v i (incₐ q) = s (incₐ q)
    simp only [heq,huq]; exact hq.2
  exact ⟨Basis.mk hlin hspan,Basis.mk_apply hlin hspan⟩

end SelectedFrame.Restriction
end Positive.Active
end
