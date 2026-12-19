import DengGraphReadScalar

/-! # Closedness of the collinearity locus for two graded readings

The storage gauge need not vary continuously. At a fixed point one may
use one chart, where tensorBack followed by a fixed projection gives
holomorphic scalar tests. A linear dependence between the varying
projections is respected by those tests. At the centre they see every
component of the graded piece. -/
noncomputable section
open Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GraphReadScalar
open Higgs.Plucker HodgeAdapter TensorGrading PiTensorProduct

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M} {k : ℤ}
variable {ι : Type} [Fintype ι]
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)
variable {X : Type} [TopologicalSpace X] [Plots X] {x : X} {F : X → Flag M}

theorem collinear_of_frequently (hF : HolAt F x) (k : ℤ) {u v : X → 𝕋}
    (hu : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u y)) x)
    (hv : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (v y)) x)
    (hne : (tensorHodgeGrading ι (grading (F x))).proj k (v x) ≠ 0)
    (he : ∃ᶠ y in 𝓝 x, u y ∈ (tensorHodgeGrading ι (grading (F y))).step k ∧
      v y ∈ (tensorHodgeGrading ι (grading (F y))).step k ∧
      ∃ c : ℂ, (tensorHodgeGrading ι (grading (F y))).proj k (u y) =
        c • (tensorHodgeGrading ι (grading (F y))).proj k (v y)) :
    ∃ c : ℂ, (tensorHodgeGrading ι (grading (F x))).proj k (u x) =
      c • (tensorHodgeGrading ι (grading (F x))).proj k (v x) := by
  classical
  let T (y : X) := tensorHodgeGrading ι (grading (F y))
  let K (y : X) := tensorBack ι (F x) (F y)
  let P := (T x).proj k
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ (P (v x))).mp hne)
  let a (y : X) := (l.comp P) (K y (u y)) / (l.comp P) (K y (v y))
  have hk : K x = LinearMap.id := tensorBack_self ι (F x)
  have h0 : (l.comp P) (K x (v x)) ≠ 0 := by rw [hk,LinearMap.id_apply]; exact hl
  have hlv := hol_tensorBack hF (F x).mem_hood hv (l.comp P)
  have ha : HolAt a x := (hol_tensorBack hF (F x).mem_hood hu (l.comp P)).div hlv h0
  refine ⟨a x, sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp ?_)⟩
  intro t
  have ht : HolAt (fun y ↦ (t.comp P) (K y (u y)) - a y * (t.comp P) (K y (v y))) x :=
    (hol_tensorBack hF (F x).mem_hood hu (t.comp P)).sub
      (ha.mul (hol_tensorBack hF (F x).mem_hood hv (t.comp P)))
  rw [map_sub, map_smul, smul_eq_mul]
  by_contra hbad
  have hb : (t.comp P) (K x (u x)) - a x * (t.comp P) (K x (v x)) ≠ 0 := by
    rw [hk, LinearMap.id_apply, LinearMap.id_apply]; exact hbad
  obtain ⟨y,⟨huy,hvy,c,hcy⟩,hty,hly,hB⟩ := (he.and_eventually
    ((ht.continuousAt.eventually_ne hb).and ((hlv.continuousAt.eventually_ne h0).and
      (hF.continuousAt.eventually ((F x).open_hood.eventually_mem (F x).mem_hood))))).exists
  have hm : u y - c • v y ∈ (T y).step (k+1) := by
    apply (proj_zero_iff (T y) (((T y).step k).sub_mem huy (((T y).step k).smul_mem c hvy))).mp
    rw [map_sub, map_smul, hcy, sub_self]
  have hz : P (K y (u y - c • v y)) = 0 :=
    (T x).proj_below (show k < k+1 by omega) (tensorBack_mem hB hm)
  have eq (d : Dual ℂ 𝕋) : (d.comp P) (K y (u y)) = c * (d.comp P) (K y (v y)) := by
    have hd : (d.comp P) (K y (u y - c • v y)) = 0 := (congrArg d hz).trans (map_zero d)
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul] at hd
    exact sub_eq_zero.mp hd
  have e : a y = c := (div_eq_iff hly).mpr (eq l)
  exact hty (sub_eq_zero.mpr ((eq t).trans (by rw [e])))

end Positive.Active.Deng.GraphReadScalar
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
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

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "p₊" => index n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Δ" => D.boundary.divisor
local notation "C₊" => r.positiveCocycle h D
local notation "P₊" => r.positiveLine h D
local notation "E₊" => Flat (σ₊) E₀

variable {U : Set D.Z.ratPt}
local notation "Cᵤ" => r.gradeReadings h D n U

theorem gradeReadings_collinear (p : OffOn Δ U) {s t : OffOn Δ U → E₊}
    (hs : (Cᵤ).LiftAt s p) (ht : (Cᵤ).LiftAt t p) (hne : t p ≠ 0)
    (he : ∃ᶠ q in 𝓝 p, ∃ c : ℂ, s q = c • t q) : ∃ c : ℂ, s p = c • t p := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  obtain ⟨u, hu, hu'⟩ := hs I hi
  obtain ⟨v, hv, hv'⟩ := ht I hi
  have hinj : Function.Injective ((Cᵤ).read I p hi) :=
    (PiTensorProduct.congr (fun _ : T₊ ↦ I.change I hi.1 hi.1)).injective
  have hne' : (Cᵤ).read I p hi (t p) ≠ 0 := fun hz ↦ hne (hinj (hz.trans (map_zero _).symm))
  have hcol := GraphReadScalar.collinear_of_frequently (ι := T₊)
    (F := fun q : OffOn Δ U ↦ I.patch.flag q.val.val) (x := p)
    ((I.patch.hol hi.1).comp (f := fun q : OffOn Δ U ↦ q.val.val) (x := p) (hol_val_val p))
    (p₊) (u := u) (v := v) hu hv ((hv'.self_of_nhds hi).2.trans_ne hne')
  suffices H : ∃ c : ℂ, (Cᵤ).proj I p (u p) = c • (Cᵤ).proj I p (v p) by
    obtain ⟨c,hc⟩ := H
    refine ⟨c, hinj ?_⟩
    rw [map_smul, ← (hu'.self_of_nhds hi).2, ← (hv'.self_of_nhds hi).2, hc]
  apply hcol
  apply (he.and_eventually (hu'.and (hv'.and ((hol_val_val p).continuousAt.eventually
    (I.open_domain.eventually_mem hi))))).mono
  rintro q ⟨⟨c,hc⟩,huq,hvq,hq⟩
  refine ⟨(huq hq).1,(hvq hq).1,c,?_⟩
  exact (huq hq).2.trans (by rw [hc, map_smul]; exact congrArg (fun z : E₊ ↦ c • z) (hvq hq).2.symm)

end SelectedFrame.Restriction
end Positive.Active
end
