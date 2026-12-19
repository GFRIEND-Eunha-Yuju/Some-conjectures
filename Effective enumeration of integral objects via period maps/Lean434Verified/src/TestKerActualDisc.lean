import TestKerDiscGram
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
local notation "Δ₀" => D.boundary.divisor
local notation "Ω₀" => OffOn Δ₀ Set.univ

/-- For the actual readings over any ordinary disc, use the positive cocycle's
own anchor. The projected Gram germ is unchanged and both the value and
the first derivative of each flat lift belong to the pure central grade. -/
theorem degree_kernel_disc_jet (k : ℤ) {a : ℕ} (x : Off Δ₀)
    (s : Fin a → (r.degreeReadings h D n k Set.univ).toMod.Raw)
    (hs : ∀ j, (r.degreeReadings h D n k Set.univ).toMod.RegAt x.val (s j))
    (hk : ∀ j, ∀ u : Tg x.val, r.readingHiggs h D n (⟨x,trivial⟩ : Ω₀) u
      ((r.degreeReadings h D n k Set.univ).offValue ⟨x,trivial⟩ (s j x.val)) = 0)
    {γ : ℂ → D.Z.ratPt} (hγ : HolAt γ 0) (he : γ 0 = x.val) :
    let Q := ((r.positiveCocycle h D).anchor x).patch.flag ∘ γ
    HolAt Q 0 ∧ Horizontal (fun t ↦ (Q t).fil) 0 ∧
    ∃ v : Fin a → ℂ → E₊,
      (∀ i, ∀ l : Dual ℂ (E₊), AnalyticAt ℂ (fun t ↦ l (v i t)) 0) ∧
      (∀ i, v i 0 ∈ (total (T₊) (Q 0)).piece k) ∧
      (∀ i, tensorFDeriv (ι := T₊) (V := E₀) (v i) 0 1 ∈ (total (T₊) (Q 0)).piece k) ∧
      ∀ᶠ t in 𝓝 0, (∀ i, v i t ∈ (total (T₊) (Q t)).step k) ∧
        gram (r.degreeReadings h D n k Set.univ).hodgeRead s (γ t) =
          Matrix.gram ℂ (fun i ↦ tensorHodgeCoords (Q t) (T₊) ((total (T₊) (Q t)).proj k (v i t))) := by
  let p : Ω₀ := ⟨x,trivial⟩
  let I : r.ResolvedPluckerChart h D := (r.positiveCocycle h D).anchor x
  have hi : p.val.val ∈ I.domain := (r.positiveCocycle h D).mem_anchor x
  let a₀ := fun q : Ω₀ ↦ q.val.val
  have ha : HolAt a₀ p := hol_val_val p
  have hi₀ : HolIsoAt a₀ p := OffOn.holIsoAt_val_val D.active_snc.isClosed univ_mem
  have hy := hi₀.hasDim_iff.mpr (D.Z.π.hasDim_an p.val.val)
  have hh : ChartHorizontal {p} (I.patch.flag ∘ a₀) :=
    ChartHorizontal.comp I.patch.horizontal I.opened I.patch.hol (p := a₀) (D := {p})
      (by rintro _ rfl; exact ha) (by rintro _ rfl; exact hi.1)
  let C := r.degreeReadings h D n k Set.univ
  have hf : HolAt I.patch.flag (a₀ p) := I.patch.hol hi.1
  have hfγ : HolAt I.patch.flag (γ 0) := by rw [he]; exact hf
  have hiγ : γ 0 ∈ I.W := by rw [he]; exact hi.1
  have hhγ := horizontal_of_disc (q := I.patch.flag) (φ := γ) (U := I.W)
    I.patch.horizontal hγ hiγ (D.Z.π.hasDim_an (γ 0))
  refine ⟨hfγ.comp hγ, hhγ, ?_⟩
  refine (I.degree_kernel_gram n k p hi s hs hk).elim (fun v e ↦ ?_)
  exact projected_disc_jet (V := E₀) (ι := T₊) (k := k) (F := I.patch.flag) (a := a₀)
    hi₀ hy (hf.comp ha) hh v e.1 e.2.1 (gram C.hodgeRead s) e.2.2 hγ he
end SelectedFrame.Restriction
end Positive.Active
end
