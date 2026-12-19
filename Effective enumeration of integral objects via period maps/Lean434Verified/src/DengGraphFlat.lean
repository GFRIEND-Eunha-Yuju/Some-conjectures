import DengGraphTensor
import DengPluckerLine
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

/-! # Removing the degree-zero step on the actual resolved overlap

The product over the closed interval contains one extra determinant of the
entire flat local system. Its transition is locally constant, not necessarily
one. The half-open interval gives the multiplicities used in (3.8).
-/
namespace Higgs.Plucker
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {M : Model V} {N : Model W} {B Q : Flag M} {C : Flag N}

theorem markedChange_full (e : V ≃ₗ[ℂ] W) (h : SameStepRanks B C) (hq : Q ∈ B.hood) :
    markedChange e h Q M.lo = markedChange e h B M.lo := by
  have hh : graphFrame B Q M.lo = graphFrame B B M.lo := by
    funext i
    unfold graphFrame
    rw [Flag.graph_eq hq (by rw [Q.pos.top]; exact Submodule.mem_top),
        Flag.graph_eq B.mem_hood (finBasis ℂ (B.fil M.lo) i).property]
  unfold markedChange
  rw [hh]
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

def flatFactor : D.Z.ratPt → ℂ := I.detProduct K {0}
def positiveFactor : D.Z.ratPt → ℂ := I.detProduct K (Finset.Ioc 0 (2 * width M))

omit [IsOpenImmersion j.hom] in
theorem factor_split (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.factor K p = I.flatFactor K p * I.positiveFactor K p := by
  unfold factor flatFactor positiveFactor
  rw [I.detProduct_eq K _ hi hk, I.detProduct_eq K _ hi hk, I.detProduct_eq K _ hi hk,
    Finset.prod_singleton, Finset.Icc_eq_cons_Ioc (mul_nonneg (show (0 : ℤ) ≤ 2 by decide) (width_nonneg M)),
    Finset.prod_cons]

omit [IsOpenImmersion j.hom] in
theorem flatFactor_eq (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.flatFactor K p = (markedChange (I.change K hi.1 hk.1) (I.ranks K hi hk) I.baseFlag 0).det := by
  rw [flatFactor, I.detProduct_eq K _ hi hk, Finset.prod_singleton]
  exact congrArg Matrix.det (markedChange_full (I.change K hi.1 hk.1) (I.ranks K hi hk) (I.in_graph hi))

theorem flatFactor_germ (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    ∀ᶠ z in 𝓝 p, I.flatFactor K z = I.flatFactor K p := by
  filter_upwards [I.open_domain.eventually_mem hi, K.open_domain.eventually_mem hk,
    I.change_germ K hi.1 hk.1] with z ui uk he
  rw [I.flatFactor_eq K ui uk, I.flatFactor_eq K hi hk, he ui.1 uk.1]

omit [IsOpenImmersion j.hom] in
theorem positiveFactor_hol : HolOn (I.positiveFactor K) (I.domain ∩ K.domain) :=
  I.hol_detProduct K (Finset.Ioc_subset_Icc_self.trans I.steps_eq.ge)

omit [IsOpenImmersion j.hom] in
theorem positiveFactor_transport (d : ℕ) (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap)
      (graphTensor d (Finset.Ioc 0 (2 * width M)) (B := I.baseFlag) (r := stepRank I.baseFlag)
        (fun _ ↦ rfl) (I.patch.flag p)) =
    I.positiveFactor K p ^ d • graphTensor d (Finset.Ioc 0 (2 * width M))
      (B := K.baseFlag) (r := stepRank I.baseFlag) (I.ranks K hi hk) (K.patch.flag p) := by
  rw [positiveFactor, I.detProduct_eq K _ hi hk]
  exact graphTensor_transport d _ (B := I.baseFlag) (C := K.baseFlag) (r := stepRank I.baseFlag)
    (fun _ ↦ rfl) (I.ranks K hi hk) (I.preserves K hi.1 hk.1).1 (K.in_graph hk)

#print axioms flatFactor_germ
#print axioms positiveFactor_transport
end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
