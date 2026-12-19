import GenusFreeCross40

/-! # Full-complement coordinates and descent to the active module -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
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
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
open Higgs.Plucker.BaseGauge
variable (x : D.Z.ratPt)
local notation "Aₓ" => normalAxes (GeneralChart.n (I₀ x)) (CrossingChart.dim (GeneralChart.C (I₀ x)))
local notation "zₓ" => fun y ↦ logBranch (Aₓ) (GeneralChart.t (I₀ x) y)
open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
local notation "aₓ" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "E₁" => chartSpace G b F.A F.q F.i₀
local notation "Δₐ" => D.boundary.divisor
local notation "eF" => r.boxToFlat h D x
local notation "ℓₓ" => r.boundaryRank h D x
local notation "Sₓ" => r.boundarySteps h D x


set_option maxHeartbeats 4200000
local notation "Qₓ" => r.boundaryFlag h D x
local notation "eₓ" => r.boundaryColumn h D x
local notation "vₓ" => r.boundaryTensorColumn h D x
local notation "Jₓ" => r.boundaryWords h D x
variable (W : Set D.Z.ratPt)
variable (n : ℕ) (d : ℤ)
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "J₊" => r.boundaryWords h D x (T₊) d
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "bₓ" => r.boundaryReading h D x W n d
local notation "incₐ" => onActive D W
local notation "Lₓ" => r.boundaryStore h D x W n
local notation "E₊" => Flat (sizeAt n (w₊) (u₊)) E₁

open private punctured_near from DengFilteredBoundaryBasis
open private punctured_locally remove_coordinate radius_near from DengFilteredBoundaryBasis

/-- Coordinates of *every* liftable germ in the original words are holomorphic
on the full complement. At each such point (and only there) the two boundary
germs agree. This does not identify the filters at the crossing. -/
theorem boundaryReading_coordinates_arbitrary :
    ∀ᶠ z in 𝓝 x, ∀ s : OffOn Δₐ W → E₊, (∀ᶠ p in punctOn Δₐ z W, (Cᵈ).LiftAt s p) →
      ∃ t : (J₊) → OffOn Δ W → ℂ, ∀ᶠ q in punctOn Δ z W,
        (∀ i, HolAt (t i) q) ∧ ∑ i, t i q • bₓ i (incₐ q) = s (incₐ q) := by
  filter_upwards [punctured_near (r.boundaryReading_liftAt_basis_arbitrary h D x W n d)]
    with z hb s hs
  have hl : ∀ᶠ q in punctOn Δ z W, ∃ t : (J₊) → OffOn Δ W → ℂ,
      (∀ i, HolAt (t i) q) ∧ ∀ᶠ u in 𝓝 q, ∑ i, t i u • bₓ i (incₐ u) = s (incₐ u) := by
    filter_upwards [punctured_locally hb,(punctOn_forget D.active_subset_w z W).eventually
      (punctured_locally hs)] with q hq hsq
    have eg : Δₐ =ᶠ[𝓝 q.val.val.val.support] Δ := by
      apply eventuallyEqSet_iff.mpr
      filter_upwards [D.snc_w_compl.isClosed.isOpen_compl.eventually_mem q.val.property] with y hy
      exact ⟨fun h ↦ D.active_subset_w h,fun h ↦ (hy h).elim⟩
    have hv : ∀ᶠ p in 𝓝 (incₐ q), ∃ B : Basis (J₊) ℂ ((Cᵈ).valueSpace p),
        ∀ i, (B i).val = bₓ i p ∧ (Cᵈ).LiftAt (bₓ i) p := by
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
    obtain ⟨w,hw,he⟩ := FilteredReadings.expansion_in_liftable_basis (C := Cᵈ) (v := bₓ)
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
  have hi : LinearIndependent ℂ (fun j ↦ bₓ j (incₐ u)) := by
    rw [show (fun j ↦ bₓ j (incₐ u)) = (fun j ↦ (B j).val) from funext fun j ↦ (hB j).1.symm]
    exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  exact Fintype.linearIndependent_iffₛ.mp hi (fun i ↦ t q i u) (fun i ↦ t u i u)
    (heu.trans hu.2.2.self_of_nhds.symm) i

/-- Recover all coefficients in the ambient local ring using an inverse
estimate with the FULL radius. Only the *forward* test for the generators
uses the active radius; no lower bound on the omitted axes is needed. -/
private theorem boundaryReading_free_dense (hw : IsOpen W) (hx : x ∈ W)
    (hf : ∀ j : J₊, ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z,
      Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖))
    (a : Equation Δ x) {α B : ℝ} (hα : α < 1) (hB : 0 < B)
    (hi : ∀ᶠ q in punctOn Δ x W, ∀ u : (J₊) → ℂ,
      ‖u‖ ≤ B * a.radius q.val.val ^ (-α) * ‖∑ j, u j • (Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖) :
    (Cᵈ).toMod.FreeAt x (J₊) := by
  choose v hv he using fun j ↦ (r.boundaryReading_weight_extension_iff h D x W n d hw j).mpr (hf j)
  refine ModSh.freeAt_iff_basis.mpr ⟨fun i ↦ (Cᵈ).sectionOf (v i),fun i ↦ (hv i).regAt_sectionOf,?_⟩
  filter_upwards [hw.mem_nhds hx,eventually_all.mpr fun i ↦ (hv i).eventually,
    punctured_near (eventually_all.mpr he),punctured_near hi,radius_near a,
    r.boundaryReading_coordinates_arbitrary h D x W n d] with z hz hvz hez hiz haz hcz
  obtain ⟨a',ha'⟩ := haz
  let w := fun i ↦ (Cᵈ).sectionOf (v i) z
  have hi' : ∀ᶠ q in punctOn Δ z W, ∀ u : (J₊) → ℂ,
      ‖u‖ ≤ B * a'.radius q.val.val ^ (-α) * ‖(Cᵈ).metric (incₐ q) (∑ j, u j • bₓ j (incₐ q))‖ := by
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
    have ht' (i : J₊) : ∃ u : HolOs z, ∀ᶠ q in punctOn Δ z W, u.rep q.val.val = t i q := by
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

/-- A failure of local freeness has a concrete witness. In the meridian
case the inverse estimate is already available with the *full* radius. -/
theorem degreeReadings_not_vbAt_obstruction (hw : IsOpen W) (hx : x ∈ W)
    (fail : ¬ (Cᵈ).toMod.VBAt x) :
    ¬ r.BoundaryMeridians h D x ∨ ∃ j : J₊, ¬ (∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z,
      Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (bₓ j (incₐ q))‖)) := by
  by_cases hm : r.BoundaryMeridians h D x
  · right
    by_contra hn
    have hf := not_exists_not.mp hn
    obtain ⟨K,_,hs,hb⟩ := r.boundaryReading_bounds h D x W n d hm
    obtain ⟨a⟩ := equation_exists D.snc_w_compl.isCartier x
    obtain ⟨B,hB,hK⟩ := hs.self_of_nhds a (1/2) (by norm_num)
    apply fail
    refine (r.boundaryReading_free_dense h D x W n d hw hx hf a (α := 1/2)
      (by norm_num) hB ?_).vbAt
    filter_upwards [hb,hK] with q hq hk u
    exact (hq.2 u).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  · exact Or.inl hm

#print axioms degreeReadings_not_vbAt_obstruction
#print axioms boundaryReading_coordinates_arbitrary
#print axioms boundaryReading_free_dense
end SelectedFrame.Restriction
end Positive.Active
end
