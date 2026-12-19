import GenusCoordinates40
import GenusFiltration40
import DengActiveMono
import DengExtraBoundary

/-! # Local freeness of the actual filtered system on the unipotent locus

The comparison is made at the germ of the reduced divisor: the two punctured
filters are not identified at a crossing of active and omitted components.
-/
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

namespace Deng
variable {X : SchFT ℂ} {A E : Set X.X} {W : Set X.ratPt} {x : X.ratPt}

theorem punctOn_of_germ_eq (i : A ⊆ E) (e : A =ᶠ[𝓝 x.val.support] E)
    {P : OffOn A W → Prop} (h : ∀ᶠ q in punctOn E x W, P (OffOn.forget i q)) :
    ∀ᶠ q in punctOn A x W, P q := by
  rw [punctOn,punct,comap_comap,away,eventually_comap,eventually_nhdsWithin_iff] at h
  have t := (punct_nhds A x).comp (punctOn_val A x W)
  have u : Tendsto (fun z : X.ratPt ↦ z.val.support) (𝓝 x) (𝓝 x.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto x
  filter_upwards [t.eventually h, (u.comp t).eventually (eventuallyEqSet_iff.mp e)] with q hq he
  have hn : q.val.val.val.support ∉ E := fun hm ↦ q.val.property (he.mpr hm)
  exact hq hn ⟨⟨q.val.val,hn⟩,q.property⟩ rfl

theorem slow_of_germ_eq (i : A ⊆ E) (e : A =ᶠ[𝓝 x.val.support] E)
    {K : OffOn A W → ℝ}
    (h : ∀ᶠ z in 𝓝 x, ∀ b : Equation E z,
      Slow (punctOn E z W) (fun q ↦ b.radius q.val.val) (K ∘ OffOn.forget i)) :
    ∀ᶠ z in 𝓝 x, ∀ a : Equation A z, Slow (punctOn A z W) (fun q ↦ a.radius q.val.val) K := by
  have u : Tendsto (fun z : X.ratPt ↦ z.val.support) (𝓝 x) (𝓝 x.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto x
  filter_upwards [h,u.eventually e.eventually_nhds] with z hz ez a ε hε
  let b : Equation E z := ⟨a.a, a.regular,
    (BlockRead.boundaryIdeal_stalk_eq_of_eventuallyEq ez).symm.trans a.gen⟩
  obtain ⟨C,hC,hb⟩ := hz b ε hε
  exact ⟨C,hC,punctOn_of_germ_eq i ez hb⟩

end Deng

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
local notation "Δ" => (Set.range D.w.hom)ᶜ
variable (x : D.Z.ratPt)
open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
local notation "Δₐ" => D.boundary.divisor
variable (W : Set D.Z.ratPt) (n : ℕ) (d : ℤ)
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "J₊" => r.boundaryWords h D x (T₊) d
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "bₓ" => r.boundaryReading h D x W n d

/-- At a point with no omitted component through it, the boundary words
trivialize the actual sheaf in every degree, including zero rank. -/
theorem degreeReadings_freeAt_boundary (hw : IsOpen W) (hx : x ∈ W)
    (hm : r.BoundaryMeridians h D x) (e : Δₐ =ᶠ[𝓝 x.val.support] Δ) :
    (Cᵈ).toMod.FreeAt x (J₊) := by
  obtain ⟨K,_,hs,hb⟩ := r.boundaryReading_bounds h D x W n d hm
  let K' : OffOn Δₐ W → ℝ := fun q ↦ if hq : q.val.val.val.support ∉ Δ then
    K ⟨⟨q.val.val,hq⟩,q.property⟩ else 0
  have he : K' ∘ OffOn.forget D.active_subset_w = K := by
    funext q
    exact dite_eq_left q.val.property
  refine FilteredReadings.freeAt_of_liftable_basis (C := Cᵈ) (v := bₓ) (K := K')
    D.active_snc hw hx ?_ (punctOn_of_germ_eq D.active_subset_w e
      (r.boundaryReading_liftAt_basis h D x W n d hm)) (slow_of_germ_eq D.active_subset_w e ?_) ?_
  · intro p
    obtain ⟨m,A,L,hAL⟩ := r.degreeReadings_chart h D n d p
    refine ⟨m,A,?_⟩
    filter_upwards [hAL] with q hq
    refine ⟨⟨?_,?_⟩, fun s hsq ↦ ((hq.2.2.2.1 s).mp hsq).2⟩
    · intro z w heq
      apply Subtype.ext
      exact (hq.2.1 _ z.property).symm.trans
        ((congrArg (L q) heq).trans (hq.2.1 _ w.property))
    · intro u
      have hu : L q u ∈ (Cᵈ).valueSpace q := hq.2.2.1 ▸ LinearMap.mem_range_self _ _
      exact ⟨⟨L q u,hu⟩,hq.1 u⟩
  · rw [he]; exact hs
  · apply punctOn_of_germ_eq D.active_subset_w e
    filter_upwards [hb] with q hq
    rw [show K' (OffOn.forget D.active_subset_w q) = K q from congrFun he q]
    exact hq

#print axioms degreeReadings_freeAt_boundary
end SelectedFrame.Restriction
end Positive.Active
end
