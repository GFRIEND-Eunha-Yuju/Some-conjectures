import DengSheetSection
import DengBaseTwist
import DengDetExtension
import DengBasePullback
import DengPluckerPower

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

/-! # The initial map of the Griffiths line
The comparison at a given tensor exponent is with the prolongation of the
power, not with the power of the prolongation. It is invertible off the
whole inverse divisor but only a morphism on the compact model. -/
variable {M' : W.T.X.Line} {N : D.Z.X.Line}

theorem griffiths_unit_section (v : Ω → ℝ) (hv : ∀ p, 0 < v p)
    (hm : ∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain →
      I.metric p.val = (length v ((𝓒).frame I) p)^2)
    (hM : BasePower h W n M')
    (hN : Prolongs D.boundary.divisor (r.griffithsLine h D ^ n) (v ^ n) N) :
    ∃ s : D.Z.X.Raw, (N / D.μ.hom.lineMap M').Reg s ∧
      ∀ p : Off (D.μ.hom ⁻¹' W.edge), IsUnit (s p.val.val.support) := by
  obtain ⟨g,hg⟩ := r.compare_powers h W D v hv hm
  have hc := r.griffiths_regularWeight h D v hv hm n
  have hb : Prolongs W.edge ((𝓑).line ^ n) (baseWeight h W ^ n) M' := hM
  exact D.unit_section (fun p => pow_pos (baseWeight_pos h W p) n)
    (fun p => pow_pos (hv p) n) hc hb hN (hg n).1 (hg n).2

theorem griffiths_eff (v : Ω → ℝ) (hv : ∀ p, 0 < v p)
    (hm : ∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain →
      I.metric p.val = (length v ((𝓒).frame I) p)^2)
    (hM : BasePower h W n M')
    (hN : Prolongs D.boundary.divisor (r.griffithsLine h D ^ n) (v ^ n) N) :
    Eff (N / D.μ.hom.lineMap M') := by
  obtain ⟨s,hs,hu⟩ := r.griffiths_unit_section h W D v hv hm hM hN
  obtain ⟨p⟩ := MetricCocycle.exists_off D.full_snc
  exact ⟨s,hs,p.val.val.support,hu p⟩

theorem griffiths_initial_map (v : Ω → ℝ) (hv : ∀ p, 0 < v p)
    (hm : ∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain →
      I.metric p.val = (length v ((𝓒).frame I) p)^2)
    (hM : BasePower h W n M')
    (hN : Prolongs D.boundary.divisor (r.griffithsLine h D ^ n) (v ^ n) N) :
    ∃ i : (D.μ.hom.lineMap M').toMod.Hom N.toMod, i ≠ 0 :=
  TorsionDet.eff_iff_hom.mp (r.griffiths_eff h W D v hv hm hM hN)

/-- One family, simultaneously for every degree and every base realization. -/
theorem griffiths_initial_family (hg : r.griffithsLogGauge h D) :
    ∃ (w : Ω → ℝ) (E : ℕ → D.Z.X.Line), (∀ p, 0 < w p) ∧
      (∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain → I.metric p.val = (length w ((𝓒).frame I) p)^2) ∧
      (∀ n : ℕ, Prolongs D.boundary.divisor (r.griffithsLine h D ^ n) (w ^ n) (E n)) ∧
      ∀ (n : ℕ) (M' : W.T.X.Line), BasePower h W n M' →
        ∃ i : (D.μ.hom.lineMap M').toMod.Hom (E n).toMod, i ≠ 0 := by
  obtain ⟨w,E,hw,hm,he,_⟩ := r.griffiths_family h D hg
  exact ⟨w,E,hw,hm,he,fun n _ hM => r.griffiths_initial_map h W D w hw hm hM (he n)⟩

#print axioms griffiths_unit_section
#print axioms griffiths_eff
#print axioms griffiths_initial_map
#print axioms griffiths_initial_family
end SelectedFrame.Restriction
end Positive.Active
end
