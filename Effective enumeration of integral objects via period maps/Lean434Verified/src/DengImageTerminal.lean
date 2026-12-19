import DengImageDet
import WholeArcWindow

/-! # The determinant on the cleared terminal image on a single deep sheet

We construct the actual positive-rank image, including its inclusion into the
terminal kernel and its finite presentation. The only positivity estimate used
below is on this image. There is no claim that local period lifts already
supply the global Hodge blocks or that estimate.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open Set Filter Topology CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction
open Deng Deng.KernelSym Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {Λ : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H Λ f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

variable (T : r.Twisted W D l)

variable {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "k₀" => Chain.lastOrder (Chain.ofGrading C) i hi

local notation "u₀" => T.terminalMap C i hi hlen hb

def Twisted.lastImage : ModSh.{0,0,0} T.B.Z.X.𝒪 := sliceSheaf (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀

def Twisted.lastRank : ℕ := sliceRank (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀

theorem Twisted.lastImage_fp : (T.lastImage C i hi hlen hb).FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  have hK := T.B.grading_kernel_fp C hb.fp k₀
  have hsrc := (dual_vbOfRank (rank_of_vb (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀))).vb.fp
  let c := contractCoeff (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀
  have hqc := ModSh.QC.range c hsrc.qc (hK.twist _).qc
  refine ModSh.FP.twist ?_ _
  refine ModSh.FP.of_surj_qc (c.codRestrict c.range (fun _ v => ⟨v, rfl⟩)) ?_ hsrc hqc
  rintro x ⟨_,v,rfl⟩
  exact ⟨v,rfl⟩

theorem Twisted.lastRank_pos : 0 < T.lastRank C i hi hlen hb := by
  have hp := grading_piece_vb C hb k₀ ((Chain.ofGrading C).lastOrder_last i hi).1
  obtain ⟨a,ha⟩ := generic_kernel_tensor ((Chain.ofGrading C).θ k₀) hp (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀
    (T.terminalMap_spec C i hi hlen hb).1
  exact sliceRank_pos (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀ ha

/-- A single exterior test at fixed slope two, not all rational slopes. -/
theorem Twisted.big_of_lastForm
    (h : ∃ b : ℕ, 0 < b ∧ ∃ φ : KernelForm (T.lastImage C i hi hlen hb)
      (T.lastRank C i hi hlen hb) (2*b) ((T.B.twist D l)^b), φ (genericPoint T.B.Z.X) ≠ 0) :
    Big (canonical T.B.Z.π) := by
  have := T.B.proj
  have := T.B.active_snc.smooth
  obtain ⟨_,hb',φ,hφ⟩ := h
  exact big_of_slice_exterior (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀ φ hφ (big_twist_of_rank (T.big l (Nat.le_succ l))
    (T.lastRank_pos C i hi hlen hb) hb')

/-- In particular, positivity of the determinant dual only on the actual
contraction image suffices. It need not be the entire terminal kernel. -/
theorem Twisted.big_of_lastBound
    (h : KernelBound (T.lastImage C i hi hlen hb) (T.lastRank C i hi hlen hb)) :
    Big (canonical T.B.Z.π) :=
  T.big_of_lastForm C i hi hlen hb (slice_test_of_bound (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀ (T.big l (Nat.le_succ l)) h)

/-- A residual big twist can be used instead, without a weak positivity estimate. -/
theorem Twisted.big_of_lastDet {L : T.B.Z.X.Line}
    (v : ((T.lastImage C i hi hlen hb).exterior (T.lastRank C i hi hlen hb)).Hom L.toMod)
    (hv : v ≠ 0) (h : Big ((T.B.twist D l)^(T.lastRank C i hi hlen hb) / L)) :
    Big (canonical T.B.Z.π) := by
  have := T.B.proj
  have := T.B.active_snc.smooth
  exact big_of_slice_det_map (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) u₀ v hv h

#print axioms Twisted.lastImage_fp
#print axioms Twisted.lastRank_pos
#print axioms Twisted.big_of_lastForm
#print axioms Twisted.big_of_lastBound
#print axioms Twisted.big_of_lastDet
end Positive.Active.SelectedFrame.Restriction
end
