import DengGradePeriod

/-! # Holomorphic representatives of the actual graded sheaf on an ordinary chart

Fix the logarithms at the centre.  The principal logarithms at other points
need not give this analytic branch.  We first lift regular sections using the
actual quotient columns on the fixed branch, then compare markings. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency true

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
set_option synthInstance.maxHeartbeats 240000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open Q478.Twelve.PolarizedDifferential Deng.BlockRead Deng.AlgebraicBlocks
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option maxRecDepth 4096
set_option autoImplicit false

namespace BoxMarking.MatrixAt
variable {r h a} {p : ℤ} {Z : SchFT ℂ} {E : Set Z.X}
    {P₁ B₁ : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    {C : WeightChart E P₁ B₁ V₁ V₂} {x : Z.ratPt}
    {hx : x.val.support ∉ E} {hi : x ∈ C.U} (N : MatrixAt r h a p C hx hi)
    {e : ℕ} {q : Z.ratPt → Cn e} {χ : Cn e → Z.ratPt}

/-- Use one branch on the whole ordinary germ, including if a coordinate
at the centre lies on the cut for the principal logarithm. -/
def fixedBranch (y : Z.ratPt) := boxBranch N.active (N.coord x) (N.coord y)

theorem fixedBranch_center : N.fixedBranch x = logBranch N.active (N.coord x) := by
  funext j
  by_cases hj : j ∈ N.active
  · simp [fixedBranch,boxBranch,logBranch,branch,hj]
  · simp [fixedBranch,boxBranch,logBranch,hj]

/-- Read a stalk in the chart's *actual* basis, projected after lifting. The
zero outside the chart is only to make the family total. -/
def sectionEval (y : Z.ratPt) : P₁ y →ₛₗ[fibreEval y] Cn k :=
  if hy : y ∈ C.U then
    basisEval (fibreEval y) (C.bu y hy).choose (fun j ↦
      (N.mark.q (N.fixedBranch y)).Q p (N.X.lift j (N.fixedBranch y)))
  else 0

theorem sectionEval_u {y : Z.ratPt} (hy : y ∈ C.U) (j : Fin C.r) :
    N.sectionEval y (C.u j y) = (N.mark.q (N.fixedBranch y)).Q p
      (N.X.lift j (N.fixedBranch y)) := by
  rw [sectionEval,dite_eq_left hy,← (C.bu y hy).choose_spec j,basisEval_basis]

theorem sectionEval_center : N.sectionEval x = N.sourceEval := by
  rw [sectionEval,dite_eq_left hi,sourceEval,N.fixedBranch_center]
  apply congrArg (basisEval (fibreEval x) (C.bu x hi).choose)
  funext j
  rw [source,QuotColumns.readAt,ProjectedFrame.read_single]
  rfl

local notation "Φ₀" => N.mark.periodAt (N.coord x) ∘ (N.coord ∘ χ)

theorem lift_column (hχ : HolAt χ (q x)) (he : χ (q x) = x) (j : Fin C.r) :
    IsSection (fun z ↦ (Φ₀ z).fil) (q x) p (N.X.lift j ∘ (N.fixedBranch ∘ χ)) := by
  have ha : AnalyticAt ℂ (N.fixedBranch ∘ χ) (q x) := by
    have hb : AnalyticAt ℂ (boxBranch N.active (N.coord x)) ((N.coord ∘ χ) (q x)) := by
      rw [Function.comp_apply,he]; exact boxBranch_analytic N.mem
    exact hb.comp (N.analytic_coord hχ he)
  have hz : (N.fixedBranch ∘ χ) (q x) ∈ logBox N.active N.δ := by
    rw [Function.comp_apply,he,N.fixedBranch_center]; exact logBranch_mem N.mem
  have hs := N.X.lift_sec N.pos N.le hz j
  exact ⟨hs.hol.comp ha, ha.continuousAt.tendsto.eventually hs.mem⟩

/-- A regular section of the source sheaf has one holomorphic lift on a
neighbourhood in ordinary coordinates.  Only a germ of a left inverse is
used; in particular the choice from `gradePeriod` works simultaneously for
all sections. -/
theorem lift_section (hχ : HolAt χ (q x)) (hl : χ ∘ q =ᶠ[𝓝 x] id)
    (s : P₁.Raw) (hs : P₁.RegAt x s) :
    ∃ f, IsSection (fun z ↦ (Φ₀ z).fil) (q x) p f ∧
      ∀ᶠ y in 𝓝 x, N.sectionEval y (s y) = (Φ₀ (q y)).Q p (f (q y)) := by
  obtain ⟨B,hB⟩ := C.bu x hi
  obtain ⟨c,hc,ec⟩ := LocalMatrix.expand hs (fun j ↦ C.ru j hi) B hB
  have he : χ (q x) = x := hl.eq_of_nhds
  let g (j : Fin C.r) (z : Cn e) := fibreEval (χ z) (c j (χ z))
  let u (j : Fin C.r) := N.X.lift j ∘ (N.fixedBranch ∘ χ)
  have hg (j : Fin C.r) : AnalyticAt ℂ (g j) (q x) := by
    have hv : HolAt (fun y : Z.ratPt ↦ fibreEval y (c j y)) (χ (q x)) := by
      rw [he]; exact (HolSheaf.regAt_values (hc j)).1
    exact holAt_iff.mp (hv.comp hχ)
  have hu (j : Fin C.r) : IsSection (fun z ↦ (Φ₀ z).fil) (q x) p (u j) :=
    N.lift_column hχ he j
  refine ⟨fun z ↦ ∑ j, g j z • u j z, ⟨?_,?_⟩,?_⟩
  · exact Finset.analyticAt_fun_sum (f := fun j ↦ g j • u j) Finset.univ
      (fun j _ ↦ (hg j).smul (hu j).hol)
  · filter_upwards [eventually_all.mpr (fun j ↦ (hu j).mem)] with z hz
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hz j)
  · filter_upwards [C.op.mem_nhds hi,hl,ec] with y hy ey cy
    change χ (q y) = y at ey
    rw [← cy,map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ,map_smul,N.sectionEval_u hy]
    have eg : g j (q y) = fibreEval y (c j y) :=
      congrArg (fun z : Z.ratPt ↦ fibreEval z (c j z)) ey
    simp only [eg,u,periodAt,Function.comp_apply,ey,fixedBranch]

/-- One common neighbourhood, also for the empty family of columns. -/
theorem lift_columns (hχ : HolAt χ (q x)) (hl : χ ∘ q =ᶠ[𝓝 x] id)
    {ι : Type} [Finite ι] (s : ι → P₁.Raw) (hs : ∀ j, P₁.RegAt x (s j)) :
    ∃ f : ι → Cn e → Cn k, (∀ j, IsSection (fun z ↦ (Φ₀ z).fil) (q x) p (f j)) ∧
      ∀ᶠ y in 𝓝 x, ∀ j, N.sectionEval y (s j y) = (Φ₀ (q y)).Q p (f j (q y)) := by
  choose f hf ef using fun j ↦ N.lift_section hχ hl (s j) (hs j)
  exact ⟨f,hf,eventually_all.mpr ef⟩

/-- The actual flat change from the branch based at `x` to the distinguished
lift at `y`. It need not be constant as a function of `y`. -/
def toPrincipal (y : Z.ratPt) :=
  r.recoordinate a (N.mark.σ (N.fixedBranch y)) (N.mark.σ (logBranch N.active (N.coord y)))

theorem fixedBranch_mem {y : Z.ratPt} (ht : N.coord y ∈ sncBox N.active N.δ) :
    N.fixedBranch y ∈ logBox N.active N.radius := by
  apply smaller_logBox N.pos N.le
  rw [← preimage_sncBox N.pos,Set.mem_preimage,fixedBranch,boxBranch_proj (t := N.coord x) N.mem ht]
  exact ht

theorem toPrincipal_carries {y : Z.ratPt} (ht : N.coord y ∈ sncBox N.active N.δ) :
    Carries (N.toPrincipal y) (N.mark.q (N.fixedBranch y))
        (N.mark.q (logBranch N.active (N.coord y))) ∧
      ∀ u v, (r.markedModel h a N.mark.u).h (N.toPrincipal y u) (N.toPrincipal y v) =
        (r.markedModel h a N.mark.u).h u v :=
  N.mark.marking_transport N.mark (N.fixedBranch_mem ht)
    (smaller_logBox N.pos N.le (logBranch_mem ht))
    (by rw [fixedBranch,boxBranch_proj (t := N.coord x) N.mem ht,logProjection_branch ht])

/-- The change of logarithm transports the *individual* graded vectors,
not just the subspace generated by the frame. -/
theorem toPrincipal_column {y : Z.ratPt} (ht : N.coord y ∈ sncBox N.active N.δ)
    (hy : y ∈ C.U) (j : Fin C.r) :
    N.toPrincipal y (N.sectionEval y (C.u j y)) =
      N.X.readAt N.pos N.le (N.coord y) (Pi.single j 1) := by
  have hc := N.toPrincipal_carries ht
  have he : N.toPrincipal y (N.X.lift j (N.fixedBranch y)) =
      N.X.lift j (logBranch N.active (N.coord y)) := by
    have ht' : logProjection N.active (N.fixedBranch y) = N.coord y := boxBranch_proj (t := N.coord x) N.mem ht
    have hg := N.mark.generalFrame_down (N.fixedBranch_mem ht)
    rw [ht'] at hg
    rw [QuotColumns.lift,QuotColumns.lift,ht',logProjection_branch ht]
    change (r.markingToFibre a _).symm ((r.markingToFibre a (N.mark.σ (N.fixedBranch y))) _) = _
    rw [LinearEquiv.symm_apply_eq]
    exact DFunLike.congr_fun hg.symm (N.X.v j (N.coord y))
  rw [N.sectionEval_u hy,← hc.1.graded_projection hc.2,he,
    QuotColumns.readAt,ProjectedFrame.read_single]
  rfl

theorem toPrincipal_sectionEval {y : Z.ratPt} (ht : N.coord y ∈ sncBox N.active N.δ)
    (hy : y ∈ C.U) (v : P₁ y) :
    N.toPrincipal y (N.sectionEval y v) = basisEval (fibreEval y) (C.bu y hy).choose
      (fun j ↦ N.X.readAt N.pos N.le (N.coord y) (Pi.single j 1)) v := by
  let B := (C.bu y hy).choose
  conv_lhs => rw [← B.sum_repr v,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smulₛₗ,map_smul,(C.bu y hy).choose_spec j,N.toPrincipal_column ht hy]

end BoxMarking.MatrixAt

open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
variable (p : ℤ)
variable (hu : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound (p+1))
    (hl : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound p)
    (hd : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound (p-1))
local notation "N₁" => r.gradeLogged h D p hu hl hd
local notation "T₁" => r.gradeChart h D p hu hl hd
local notation "d₁" => D.boundary.divisor
local notation "L₁" => r.gradeActive h D p hu hl hd
local notation "Λ" => RingSh.Map.pullMod (D.Z.π.anHolMap cxPt) (logCotangent D.Z.π d₁)
variable {i x : D.Z.ratPt} (hx : x.val.support ∉ (Set.range D.w.hom)ᶜ)
    (hi : x ∈ (r.gradeChart h D p hu hl hd i).U)
    {e : ℕ} {w : Fin e → D.Z.X.Raw}

local notation "M₁" => r.gradeMark h D p hu hl hd (i := i) (x := x) hx hi
local notation "G₁" => r.generalGrade h D p

/-- At every ordinary point of the original chart, the fixed-branch readout
recovers the actual `gradeMark` there, in the marking at that point. -/
theorem gradeSection_transport {y : D.Z.ratPt} (hy : y.val.support ∉ Δ)
    (hiy : y ∈ (T₁ i).U) (v : G₁ y) :
    (M₁).toPrincipal y ((M₁).sectionEval y v) =
      (r.gradeMark h D p hu hl hd (i := i) (x := y) hy hiy).sourceEval v :=
  (M₁).toPrincipal_sectionEval
    (r.gradeMark h D p hu hl hd (i := i) (x := y) hy hiy).mem hiy v

#print axioms BoxMarking.MatrixAt.sectionEval_center
#print axioms BoxMarking.MatrixAt.lift_column
#print axioms BoxMarking.MatrixAt.lift_section
#print axioms BoxMarking.MatrixAt.lift_columns
#print axioms BoxMarking.MatrixAt.toPrincipal_carries
#print axioms BoxMarking.MatrixAt.toPrincipal_sectionEval
#print axioms gradeSection_transport
end SelectedFrame.Restriction
end Positive.Active
end
