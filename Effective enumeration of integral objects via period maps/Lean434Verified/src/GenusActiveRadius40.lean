import GenusActiveMark40
import DengGradeChoose
/-! # A reduced equation using just the selected axes of the same period chart -/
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

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

namespace GeneralChart
open GriffithsPatch BoxMarking Deng.MetricCocycle
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.inc SheetModel.integral SheetModel.smooth SheetModel.proj
variable {r h a} {W : WindowCompletion P.O} {Y : SchFT ℂ} {π : Y ⟶ P.O} {d : ℕ}
    {D : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) d}
    {x : D.Z.ratPt} (I : r.GeneralChart h a D x)
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement
local notation "E₁" => D.μ.hom ⁻¹' W.edge
local notation "β" => restrictMap D.μ W.edge
local notation "T₁" => HolCocycle.pullAlong (baseCocycle h W) (β) (HolCocycle.hol_restrict D.μ W.edge)
local notation "A₁" => normalAxes I.n I.C.dim
local notation "O₁" => I.omittedAxes.toFinset
local notation "K₁" => (A₁) \ (O₁)
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 850000
open Scheme.IdealSheafData
set_option maxRecDepth 4096
/-- The labelling of local equations may differ by a permutation from the
original one. Only the equality of their selection tests is used. -/
theorem active_equation (d : I.LogData) :
    ∃ e : Equation D.boundary.divisor x, ∀ᶠ z in 𝓝 x,
      e.radius z = ∏ i ∈ (K₁), ‖I.t z i‖ := by
  classical
  obtain ⟨σ,hσ⟩ := d.labelled_selection.1
  let S := D.boundary.selected
  let J' := D.boundary.J
  let K := fun j ↦ (J' j).stalk x.val.support
  let b : Fin I.n ↪ Fin D.boundary.n := σ.toEmbedding.trans (Function.Embedding.subtype _)
  let L : Finset (Fin I.n) := Finset.univ.filter (fun i ↦ b i ∈ S)
  let w := fun i : Fin I.n ↦ d.w (i.castAdd I.C.dim)
  have hs : D.Z.π.SNC J' := by rw [← D.μ.over]; exact D.boundary.hs
  have he : (boundaryIdeal D.boundary.divisor).stalk x.val.support = ∏ i ∈ L, K (b i) := by
    let f := Function.Embedding.subtype S
    have h₁ : (boundaryIdeal D.boundary.divisor).stalk x.val.support = ∏ j ∈ Finset.univ.map f, K j := by
      change (boundaryIdeal (locus J' f)).stalk x.val.support = _
      rw [ideal_eq hs f,stalk_prod,Finset.prod_map]
    rw [h₁,← Finset.prod_map]
    symm
    apply Finset.prod_subset
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_map.mpr ⟨⟨b i,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,rfl⟩
    · intro j hj hn
      rw [Ideal.one_eq_top]
      by_contra h
      have hm := (J' j).mem_support_iff_stalk_ne_top.mpr h
      obtain ⟨i,hi⟩ := σ.surjective ⟨j,hm⟩
      have hb : b i = j := congrArg Subtype.val hi
      apply hn
      refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hb⟩
      rw [hb]
      obtain ⟨j',_,rfl⟩ := Finset.mem_map.mp hj
      exact j'.property
  have hr : D.Z.X.RegAt x.val.support (∏ i ∈ L, w i) :=
    (D.Z.X.regAtSubring x.val.support).prod_mem fun i _ ↦ d.near.self_of_nhds.1.1 _
  have hg : (boundaryIdeal D.boundary.divisor).stalk x.val.support =
      Ideal.span {(∏ i ∈ L, w i) x.val.support} := by
    rw [he,Finset.prod_apply,← Ideal.prod_span_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ (hσ i).1
  have hl : (K₁) = L.image (Fin.castAdd I.C.dim) := by
    ext j
    constructor
    · intro hj
      obtain ⟨ha,ho⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      by_contra hn
      exact ho (Set.mem_toFinset.mpr ⟨i,(hσ i).2.mp hn,rfl⟩)
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
      intro ho
      obtain ⟨i',hi',heq⟩ := Set.mem_toFinset.mp ho
      obtain rfl := Fin.castAdd_injective I.n I.C.dim heq
      exact (hσ _).2.mpr hi' (Finset.mem_filter.mp hi).2
  refine ⟨⟨_,hr,hg⟩,?_⟩
  filter_upwards [d.normal_eval] with z hz
  change ‖z.val.eval (∏ i ∈ L, w i)‖ = _
  rw [map_prod,norm_prod,hl,Finset.prod_image (Fin.castAdd_injective _ _).injOn]
  apply Finset.prod_congr rfl
  intro i _
  simp only [t,crossingCoord,Mixed.join,Fin.append_left,hz,w]

#print axioms active_equation
end GeneralChart
end SelectedFrame.Restriction
end Positive.Active
end
