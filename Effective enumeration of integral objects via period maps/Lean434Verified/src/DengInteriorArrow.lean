import DengOneDegree
import DengLowerSheet

/-! # The marked nonvanishing arrow on the deep sheet
The section used for the top block is an actual isomorphism on each
stalk at the support of an interior complex point. We do not take an
arbitrary nonzero element of the space of global morphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Function
namespace Positive.Active.Deng
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
variable {X : Scheme.{0}} [IsIntegral X] {A B : X.Line}

theorem arrow_of_marked_section {S : Set X} (hn : S.Nonempty) {s : X.Raw}
    (hs : (B / A).Reg s) (hu : ∀ x ∈ S, IsUnit (s x)) :
    ∃ i : A.toMod.Hom B.toMod, i ≠ 0 ∧ (∀ x, Function.Injective (i x)) ∧
      (∀ x ∈ S, Function.Bijective (i x)) ∧ ∀ x, ModSh.lineCoeff i x = s x := by
  rw [div_eq_mul_inv,mul_comm] at hs
  let i : A.toMod.Hom B.toMod := ModSh.homOfLine s (fun x _ ↦ hs x)
  have he (x : X) : ModSh.lineCoeff i x = s x := by
    change (1 : X.Os x) * s x = s x
    exact one_mul _
  have hi : i ≠ 0 := by
    obtain ⟨x,hx⟩ := hn
    intro hz
    apply (hu x hx).ne_zero
    rw [← he x,hz]; rfl
  have hinj := line_injective i (TopIdentify.generic_ne B.vb hi)
  refine ⟨i,hi,hinj,fun x hx => ⟨hinj x,?_⟩,he⟩
  intro b
  obtain ⟨u,hu⟩ := hu x hx
  let c : X.Os x := b
  let a : X.Os x := c * (u⁻¹).val
  refine ⟨a,?_⟩
  change c * (u⁻¹).val * s x = c
  rw [← hu,mul_assoc]
  simp
end Positive.Active.Deng
end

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

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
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
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open GriffithsPatch
attribute [local instance] WindowCompletion.inc
variable (W : WindowCompletion P.O) {A : SchFT ℂ} {π : A ⟶ P.O} {m n : ℕ}
    (D : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "𝓒" => r.griffithsCocycle h D
local notation "𝓑" => baseCocycle h W
local notation "Ω" => Off D.boundary.divisor
attribute [local instance] SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 700000

local notation "Ω₀" => Off (D.μ.hom ⁻¹' W.edge)

/-- No upper bound on the target metric is imposed. In particular this
can be used before constructing a full adapted prolongation. -/
def LowerTop (n : ℕ) (N : D.Z.X.Line) : Prop :=
  ∃ v, Presents D.boundary.divisor (r.griffithsLine h D ^ n) N v (fun V s =>
    TopIdentify.Lower D.boundary.divisor V (length (r.resolvedWeight h W D ^ n) s))

theorem lowerTop_of_marked {N : D.Z.X.Line} (hm : r.MarkedTop h W D n N) :
    r.LowerTop h W D n N := by
  obtain ⟨v,hv⟩ := hm
  refine ⟨v, fun y => ?_⟩
  obtain ⟨U,a,u,ho,hy,ha,hu,hb⟩ := hv y
  exact ⟨U,a,u,ho,hy,ha,hu,TopIdentify.lower_of_adapted D.active_snc hb⟩

/-- On the interior the chosen homomorphism is a stalk isomorphism,
not just generically nonzero. No inverse bound downstairs. -/
theorem interior_of_opposite_bounds {M' : W.T.X.Line} {N : D.Z.X.Line}
    (hM : UpperPower h W n M') (hN : r.LowerTop h W D n N) :
    ∃ i : (D.μ.hom.lineMap M').toMod.Hom N.toMod, i ≠ 0 ∧
      (∀ x, Function.Injective (i x)) ∧ ∀ p : Ω₀, Function.Bijective (i p.val.val.support) := by
  obtain ⟨u,hu⟩ := hM
  obtain ⟨v,hv⟩ := hN
  obtain ⟨g,hg⟩ := r.compare_powers h W D _ (r.resolvedWeight_pos h W D) (r.resolvedWeight_sq h W D)
  have hc := r.griffiths_regularWeight h D _ (r.resolvedWeight_pos h W D) (r.resolvedWeight_sq h W D) n
  obtain ⟨i,hi,hj,hb⟩ := D.lower_inclusion (fun p => pow_pos (baseWeight_pos h W p) n)
    (fun p => pow_pos (r.resolvedWeight_pos h W D p) n) hc hu hv (hg n).1 (hg n).2
  exact ⟨i,hi,hj,fun q => (hb q).1⟩

/-- On the interior the chosen homomorphism is a stalk isomorphism,
not just generically nonzero. No inverse bound downstairs. -/
theorem interior_of_upper {M' : W.T.X.Line} {N : D.Z.X.Line}
    (hM : UpperPower h W n M') (hN : r.MarkedTop h W D n N) :
    ∃ i : (D.μ.hom.lineMap M').toMod.Hom N.toMod, i ≠ 0 ∧
      (∀ x, Function.Injective (i x)) ∧ ∀ p : Ω₀, Function.Bijective (i p.val.val.support) :=
  r.interior_of_opposite_bounds h W D hM (r.lowerTop_of_marked h W D hN)

#print axioms lowerTop_of_marked
#print axioms interior_of_opposite_bounds
#print axioms arrow_of_marked_section
#print axioms interior_of_upper
end SelectedFrame.Restriction
end Positive.Active
end
