import DengGraphFlat
import DengGraphHol
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

/-! # Squared metric on the positive-step Griffiths line

The lowest step is the entire local system. Its graph Gram matrix is
constant in a fixed marking, though different markings need not give the
same matrix. Omitting it therefore preserves the normalized potential.
-/
namespace Higgs.Plucker
open scoped ComplexConjugate
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {M : Model V} {N : Model W} {B Q : Flag M} {C R : Flag N}

def tailMetric (B Q : Flag M) : ℝ := ‖∏ p ∈ Finset.Ioc M.lo M.hi, (graphGram B Q p).det‖

theorem tailMetric_pos (hb : Q ∈ B.hood) : 0 < tailMetric B Q :=
  norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ graphGram_det_ne hb p)

theorem graphGram_full (hb : Q ∈ B.hood) : graphGram B Q M.lo = graphGram B B M.lo := by
  have h : graphFrame B Q M.lo = graphFrame B B M.lo := by
    funext i
    unfold graphFrame
    rw [Flag.graph_eq hb (by rw [Q.pos.top]; exact Submodule.mem_top),
        Flag.graph_eq B.mem_hood (finBasis ℂ (B.fil M.lo) i).property]
  unfold graphGram
  rw [h]

theorem pluckerMetric_split (hl : M.lo ≤ M.hi) (hb : Q ∈ B.hood) :
    pluckerMetric B Q = ‖(graphGram B B M.lo).det‖ * tailMetric B Q := by
  change ‖∏ p ∈ Finset.Icc M.lo M.hi, (graphGram B Q p).det‖ = _
  rw [Finset.Icc_eq_cons_Ioc hl, Finset.prod_cons, norm_mul, graphGram_full hb]
  rfl

theorem graphPotential_eq_log_tail (hl : M.lo ≤ M.hi) (hb : Q ∈ B.hood) :
    graphPotential B Q = -Real.log (tailMetric B Q) + Real.log (tailMetric B B) := by
  have h0 := norm_ne_zero_iff.mpr (graphGram_det_ne B.mem_hood M.lo)
  rw [graphPotential_eq_log_metric hb, pluckerMetric_split hl hb,
    pluckerMetric_split hl B.mem_hood, Real.log_mul h0 (tailMetric_pos hb).ne',
    Real.log_mul h0 (tailMetric_pos B.mem_hood).ne']
  ring

theorem tailMetric_marked {e : V ≃ₗ[ℂ] W} (h : SameStepRanks B C)
    (lo : M.lo = N.lo) (hi : M.hi = N.hi) (he : Carries e Q R)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (hc : R ∈ C.hood) :
    tailMetric B Q = ‖∏ p ∈ Finset.Ioc M.lo M.hi, (markedChange e h Q p).det‖ ^ 2 *
      tailMetric C R := by
  simp only [tailMetric, graphGram_det_marked h he iso hc, Finset.prod_mul_distrib, ← map_prod,
    norm_mul, Complex.norm_conj, ← lo, ← hi, sq]
  ring

#print axioms graphPotential_eq_log_tail
#print axioms tailMetric_marked
end Higgs.Plucker
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D
namespace ResolvedPluckerChart
variable {r h D} (I K : r.ResolvedPluckerChart h D) {p : D.Z.ratPt}

omit [IsOpenImmersion j.hom] in
def positiveMetric (p : D.Z.ratPt) : ℝ := tailMetric I.baseFlag (I.patch.flag p)

omit [IsOpenImmersion j.hom] in
theorem positiveMetric_pos (hi : p ∈ I.domain) : 0 < I.positiveMetric p :=
  tailMetric_pos (I.in_graph hi)

omit [IsOpenImmersion j.hom] in
theorem positiveMetric_glue (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.positiveMetric p = ‖I.positiveFactor K p‖ ^ 2 * K.positiveMetric p := by
  rw [positiveFactor, I.detProduct_eq K _ hi hk]
  exact tailMetric_marked (I.ranks K hi hk) rfl rfl (I.preserves K hi.1 hk.1).1
    (I.preserves K hi.1 hk.1).2 (K.in_graph hk)

omit [IsOpenImmersion j.hom] in
theorem positiveMetric_potential (hi : p ∈ I.domain) :
    graphPotential I.baseFlag (I.patch.flag p) =
      -Real.log (I.positiveMetric p) + Real.log (tailMetric I.baseFlag I.baseFlag) :=
  graphPotential_eq_log_tail (mul_nonneg (show (0 : ℤ) ≤ 2 by decide) (width_nonneg M)) (I.in_graph hi)

end ResolvedPluckerChart

def positiveCocycle : HolCocycle Ω 𝓘 where
  domain I := Subtype.val ⁻¹' I.domain
  opened I := I.open_domain.preimage continuous_subtype_val
  cover := (r.griffithsCocycle h D).cover
  factor I K p := I.positiveFactor K p.val
  hol I K _ hi hk := (I.positiveFactor_hol K ⟨hi,hk⟩).comp regAt_subtype_val
  ne I K _ hi hk := I.detProduct_ne K _ hi hk
  cocycle I K T _ hi hk ht := I.detProduct_comp K T _ hi hk ht

def positiveLine : HolLine Ω := (r.positiveCocycle h D).line

theorem positiveLine_spec :
    ∃ (u : 𝓘 → (HolSheaf Ω).Rawˣ) (w : Ω → ℝ), (∀ p, 0 < w p) ∧
      (∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain →
        (r.positiveLine h D).RegAt p (u I) ∧ I.positiveMetric p.val = ‖vals (u I).val p‖ ^ 2 * w p) ∧
      ∀ (I K : 𝓘) (p : Ω), p.val ∈ I.domain → p.val ∈ K.domain →
        holGerm p (fun q : Ω => I.positiveFactor K q.val) =
          (↑((u K)⁻¹) * (u I).val : (HolSheaf Ω).Raw) p := by
  let C := r.positiveCocycle h D
  obtain ⟨w,hw,hm⟩ := C.glue_metric (fun I p => I.positiveMetric p.val)
    (fun I _ hp => I.positiveMetric_pos hp) (fun I K _ hi hk => I.positiveMetric_glue K hi hk)
  exact ⟨C.frame, w, hw, fun _ _ hi => ⟨C.regular hi,hm _ _ hi⟩,
    fun _ _ _ hi hk => C.germ_ratio hi hk⟩

#print axioms positiveLine_spec
#print axioms ResolvedPluckerChart.positiveMetric_potential
end SelectedFrame.Restriction
end Positive.Active
end
