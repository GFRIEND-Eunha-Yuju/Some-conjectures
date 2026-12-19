import DengArcSheet
import WholeMinimalWindow
import WholeLiftCertificate

/-! # A single terminal Higgs kernel on a single sheet per positive node

The interval of depths, the compactification and the quotient are not inputs to
an arithmetic algorithm.  Only the choice on *one* irreducible sheet of *one*
part of each positive node must work.  The construction of the filtered extension,
its first section and terminal generation are not inferred from the local lifts.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe i
namespace Positive.Active.SelectedFrame
open Deng Higgs PathGeneration.LocalSystem OrderComparison
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {Q : FinitePatch J}
  {F : SelectedFrame G H L f Q} {l : ℕ} (X : F.SectionModel l)

/-- The grading, first map and kernel live on precisely the deep sheet whose
boundary corrections have already been constructed. No numerical canonical
or quotient test is asked for. -/
def SectionModel.Terminal : Prop :=
  ∃ (U : ModSh.{0,0,0} X.T.B.Z.X.𝒪)
    (C : Grading (logCotangent X.T.B.Z.π X.T.B.boundary.divisor) U)
    (j : (X.T.B.μ.hom.lineMap X.D).toMod.Hom U), j ≠ 0 ∧
    (Chain.ofGrading C).p₀ ≤ l ∧
    ∃ hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB,
      ∀ k, (Chain.ofGrading C).Last j k → X.T.B.kernelSpans C hb k

theorem SectionModel.cut_of_terminal (h : X.Terminal) : CanonicalCut X.T.B.Z (pullLine X.j) := by
  obtain ⟨U,C,j,hj,hlen,hb,hgen⟩ := h
  exact (X.T.hyperplane_iff X.j).mpr (X.T.big_of_kernelSpans_arc C j hj hlen hb hgen)

#print axioms SectionModel.cut_of_terminal
end Positive.Active.SelectedFrame

namespace Positive.Whole
open NumberField Q478.External
attribute [local instance] NormalModification.qc FinitePatch.inc PolarizedCover.addW
  PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
namespace NormalModification
variable {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  {A : AtlasAction D a π} (M : NormalModification A) [IsAffine Z]
  (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π] [IsSFT (pullback.fst b D.p)]
  [IsClosedImmersion (pullback.lift π a e)] (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D b))
local notation "p" => M.O.ι.fromNormalization

def OneKernel : Prop :=
  letI := FlagIsometry.finiteDimensional_real L.cover.b
  ∃ (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z))) (l : ℕ)
    (X : (M.frameOn e C Q hQ L.cover).SectionModel l), X.Terminal

theorem minimal_of_one_kernel (h : M.OneKernel e L) : M.MinimalSection e L := by
  let := FlagIsometry.finiteDimensional_real L.cover.b
  obtain ⟨C,Q,hQ,l,X,ht⟩ := h
  exact ⟨C,Q,hQ,l,X,X.cut_of_terminal ht⟩

theorem window_of_one_kernel (h : M.OneKernel e L) : ComplexWindow M.action (p ⁻¹ᵁ M.O) :=
  M.window_of_minimal_section e L (M.minimal_of_one_kernel e L h)

#print axioms minimal_of_one_kernel
#print axioms window_of_one_kernel
end NormalModification

variable {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}

/-- Carry the positivity of the dimension through the field pullback; the
callback may choose its own part. In particular there is no quantification
over all the components of the complex normalization. -/
theorem complex_patches_of_positive_place [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    (ρ : K →+* ℂ)
    (h : ∀ {Y : Scheme.{0}} {y : Y ⟶ Sp ℂ} {c : Y ⟶ D.U}
      (ec : y ≫ Sp.map ρ ≫ b = c ≫ D.p)
      [IsAffine Y] [LocallyOfFiniteType y] [AlgebraicGeometry.IsReduced Y]
      [IsClosedImmersion (pullback.lift y c ec)], NodeSaturated D c y →
      ∀ (B : AtlasAction D c y) (N : NormalModification B), N.O = y.smoothLocus →
      0 < topologicalKrullDim Y →
      ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O)) : ComplexPatches D b := by
  intro W w α e hw hr hd hs ha ht B M hm _
  let i := Sp.map ρ
  let v := pullback.fst w i
  let r := pullback.snd w i
  have sq := IsPullback.of_hasPullback w i
  obtain ⟨haf,hft,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have ec : r ≫ i ≫ b = (v ≫ α) ≫ D.p := by
    rw [← Category.assoc, ← sq.w, Category.assoc, e, Category.assoc]
  have hc := node_relative_closed_baseChange e sq ec
  have := mono_prod_lift_of_relative_closed ec
  obtain ⟨N,hn⟩ := (B.baseChange sq).normal_modification
  exact M.complex_of_place sq N hm hn (h ec (hs.baseChange sq) _ N hn (positive_field_pullback sq hd))

variable (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))

/-- This is the additional geometric input, not a field of `RealLocalLift`. -/
def NodeKernels : Prop :=
  ∀ {Y : Scheme.{0}} {y : Y ⟶ Sp ℂ} {c : Y ⟶ D.U}
      (ec : y ≫ Sp.map ρ ≫ b = c ≫ D.p)
      [IsAffine Y] [LocallyOfFiniteType y] [AlgebraicGeometry.IsReduced Y]
      [IsClosedImmersion (pullback.lift y c ec)], NodeSaturated D c y →
      ∀ (B : AtlasAction D c y) (N : NormalModification B), N.O = y.smoothLocus →
      0 < topologicalKrullDim Y → N.OneKernel ec L

theorem complex_patches_of_node_kernels [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    (h : NodeKernels ρ L) : ComplexPatches D b := by
  apply complex_patches_of_positive_place (D := D) (b := b) ρ
  intro Y y c ec ha hy hr hc sat B N hn hd
  exact N.window_of_one_kernel ec L (h ec sat B N hn hd)

#print axioms complex_patches_of_positive_place
#print axioms complex_patches_of_node_kernels
end Positive.Whole
end
