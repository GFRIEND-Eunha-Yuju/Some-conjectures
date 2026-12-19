import PMKerDegree42
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 1940
namespace Positive.Active.Deng.FilteredReadings
open SatSingular.GraphKernel
variable {Y : SchFT ℂ} {D : Set Y.X} {ι E W W' : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    (C : FilteredReadings D Set.univ ι E W)

/-- Simultaneous Gram identity in one marking. No conditions on the rank
or independence, and no choice of an algebraic frame, are needed. -/
theorem gram_of_local_projections {a : ℕ} (i : ι) (p : OffOn D Set.univ)
    (A : OffOn D Set.univ → E → W') (s : Fin a → C.toMod.Raw)
    (v : Fin a → OffOn D Set.univ → E)
    (hi : ∀ᶠ q in 𝓝 p, C.domain i q)
    (he : ∀ q, ∀ h : C.domain i q, ∀ x y,
      inner ℂ (C.metric q x) (C.metric q y) = inner ℂ (A q (C.read i q h x)) (A q (C.read i q h y)))
    (hv : ∀ j, ∀ᶠ q in 𝓝 p, ∀ h : C.domain i q,
      v j q ∈ C.step i q ∧ C.proj i q (v j q) = C.read i q h (C.offValue q (s j q.val.val))) :
    ∀ᶠ q in 𝓝 p, (∀ j, v j q ∈ C.step i q) ∧ gram C.hodgeRead s q.val.val =
      Matrix.gram ℂ (fun j ↦ A q (C.proj i q (v j q))) := by
  filter_upwards [hi, eventually_all.mpr hv] with q hq h
  refine ⟨fun j ↦ (h j hq).1, ?_⟩
  rw [gram,dite_eq_left q.val.property]
  ext j l
  rw [Matrix.gram_apply,Matrix.gram_apply,(h j hq).2,(h l hq).2]
  exact he q hq _ _
end Positive.Active.Deng.FilteredReadings
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
open PolyDisc Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
open Deng.GraphReadChart Deng.TensorGrading ImmersedPolarized Q478.Twelve.PolarizedDifferential
open Deng.SatSingular.GraphKernel
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "E₊" => Flat (σ₊) E₀
set_option backward.isDefEq.respectTransparency false
namespace ResolvedPluckerChart
variable {r h D} (I : r.ResolvedPluckerChart h D)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
local notation "Δ₀" => D.boundary.divisor
local notation "Ω₀" => OffOn Δ₀ Set.univ

/-- Actual graph tensor: the same finite family of holomorphic representatives
computes the germ of the *whole* Gram matrix and has no derivative component
in the next lower grade at the centre. The kernel is tested only there. -/
theorem degree_kernel_gram (k : ℤ) {a : ℕ} (p : Ω₀) (hi : p.val.val ∈ I.domain)
    (s : Fin a → (r.degreeReadings h D n k Set.univ).toMod.Raw)
    (hs : ∀ j, (r.degreeReadings h D n k Set.univ).toMod.RegAt p.val.val (s j))
    (hk : ∀ j, ∀ u : Tg p.val.val, r.readingHiggs h D n p u
      ((r.degreeReadings h D n k Set.univ).offValue p (s j p.val.val)) = 0) :
    ∃ v : Fin a → Ω₀ → E₊, (∀ j, ∀ l : Dual ℂ (E₊), HolAt (fun q ↦ l (v j q)) p) ∧
      (∀ j, ∀ w : Tg p, tensorDerHol (ι := T₊) (V := E₀) (v j) p w ∈
        (r.degreeReadings h D n k Set.univ).step I p) ∧
      ∀ᶠ q in 𝓝 p, (∀ j, v j q ∈ (r.degreeReadings h D n k Set.univ).step I q) ∧
        gram (r.degreeReadings h D n k Set.univ).hodgeRead s q.val.val =
          Matrix.gram ℂ (fun j ↦ tensorHodgeCoords (I.patch.flag q.val.val) (T₊)
            ((r.degreeReadings h D n k Set.univ).proj I q (v j q))) := by
  let C := r.degreeReadings h D n k Set.univ
  have hl (j : Fin a) := C.liftAt_offValue_of_regAt p (s := s j) (hs j)
  have hcol (j : Fin a) := I.degree_kernel_derivative n k (p := p) hi univ_mem (hl j) (hk j)
  let v := fun j ↦ Classical.choose (hcol j)
  have hv (j : Fin a) := Classical.choose_spec (hcol j)
  refine ⟨v, fun j ↦ (hv j).1, fun j ↦ (hv j).2.2, ?_⟩
  exact C.gram_of_local_projections I p (fun q ↦ tensorHodgeCoords (I.patch.flag q.val.val) (T₊)) s v
    ((hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi))
    (fun q hq ↦ I.degree_pairing n k (p := q) hq) (fun j ↦ (hv j).2.1)
end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
