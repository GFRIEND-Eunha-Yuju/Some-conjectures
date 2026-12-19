import DengGenericOpen
import DengKernelFP
import DengSymFP

/-! # Reflexive powers of actual terminal kernels on a smooth projective sheet

All finite presentations, including that of the possibly singular kernel,
are constructed here.  The geometric input is a statement about generation
by *global* sections, for a single auxiliary line independent of the slope.
This argument does not establish Hodge-theoretic weak positivity itself. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
open KernelSym
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsLocallyNoetherian X] {K : ModSh.{0,0,0} X.𝒪}

/-- `(Sym^d(K^∨))^∨∨`, computed from the presentation of K alone. -/
abbrev dualPower (hK : K.FP) (d : ℕ) : ModSh.{0,0,0} X.𝒪 :=
  hull (symSheaf_fp (dual_fp hK) d) (dual_fp (symSheaf_fp (dual_fp hK) d))

theorem dualPower_fp (hK : K.FP) (d : ℕ) : (dualPower hK d).FP :=
  dual_fp (dual_fp (symSheaf_fp (dual_fp hK) d))

variable [IsIntegral X]

/-- A fixed twist is sufficient; the open and denominator may vary with s. -/
def PowerSpans (hK : K.FP) (L : X.Line) : Prop :=
  ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧ SpansOpen ((dualPower hK (s*b)).twist (L^b))

omit [IsIntegral X] in
/-- On a locally Noetherian model the apparent extra choices of presentations
in `WeakDual` are redundant. -/
theorem weakDual_iff_powerSpans (hK : K.FP) :
    WeakDual K ↔ ∀ L : X.Line, L.IsAmple → PowerSpans hK L := by
  constructor
  · rintro ⟨hK',h⟩ L hL s hs
    obtain ⟨b,hb,hp,hd,ho⟩ := h L hL s hs
    exact ⟨b,hb,ho⟩
  · intro h
    refine ⟨hK,fun L hL s hs => ?_⟩
    obtain ⟨b,hb,ho⟩ := h L hL s hs
    exact ⟨b,hb,symSheaf_fp (dual_fp hK) (s*b),dual_fp _,ho⟩

theorem PowerSpans.dualTests {hK : K.FP} {L : X.Line} (h : PowerSpans hK L)
    (π : X ⟶ Sp ℂ) [IsProper π] : DualTests K := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  apply ReflexiveGeneration.dualTests (hK := hK) (T := L)
  intro s hs
  obtain ⟨b,hb,ho⟩ := h s hs
  exact ⟨b,hb,symSheaf_fp (dual_fp hK) (s*b),dual_fp _,ho.generic⟩

#print axioms dualPower_fp
#print axioms weakDual_iff_powerSpans
#print axioms PowerSpans.dualTests
end Positive.Active.Deng

namespace Positive.Active.SheetModel
open Higgs Deng OrderComparison
attribute [local instance] SheetModel.integral
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {m : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (B : SheetModel π j test m) {E : ModSh.{0,0,0} B.Z.X.𝒪}
    (C : Grading (logCotangent B.Z.π B.boundary.divisor) E)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB) (k : ℕ)

/-- The underlying sheaves are determined by this particular model and
Higgs grading. No separately supplied local freeness of their kernels. -/
def kernelSpans : Prop := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.Z.π
  exact ∃ L : B.Z.X.Line, PowerSpans (B.grading_kernel_fp C hb.fp k) L

theorem kernelSpans_of_weakDual (h : WeakDual ((Chain.ofGrading C).θ k).ker.mod) :
    B.kernelSpans C hb k := by
  have := B.proj
  have := LocallyOfFiniteType.isLocallyNoetherian B.Z.π
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple B.Z.π
  exact ⟨L,(weakDual_iff_powerSpans (B.grading_kernel_fp C hb.fp k)).mp h L hL.isAmple⟩

theorem dualTests_of_kernelSpans (h : B.kernelSpans C hb k) :
    DualTests ((Chain.ofGrading C).θ k).ker.mod := by
  have := B.proj
  have : IsProper B.Z.π := IsProjective.isProper B.Z.π
  obtain ⟨L,hL⟩ := h
  exact hL.dualTests B.Z.π

#print axioms kernelSpans_of_weakDual
#print axioms dualTests_of_kernelSpans
end Positive.Active.SheetModel
open Set Filter Topology CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction
open Deng Higgs OrderComparison Resolved PathGeneration.LocalSystem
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
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

/-- An arbitrary prescribed source, testing only the last outgoing kernel. -/
theorem Twisted.ordinary_of_kernelSpans (T : r.Twisted W D l) [Nontrivial T.B.Z.X]
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (h : ∀ k, (Chain.ofGrading C).Last i k → T.B.kernelSpans C hb k) (A : T.B.Z.X.Line) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : A.toMod.Hom (power (cotangent T.B.Z.π) m),
      ∀ x, Function.Injective (g x) :=
  T.ordinary_inclusion C i hi hlen hb
    (fun k hk => T.B.dualTests_of_kernelSpans C hb k (h k hk)) A

/-- Both higher-dimensional positivity tests are still explicit hypotheses. -/
theorem Twisted.sheet_of_kernelSpans (T : r.Twisted W D l)
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (h : ∀ k, (Chain.ofGrading C).Last i k → T.B.kernelSpans C hb k)
    (hcan : CanonicalTest T.B.Z.π) (hq : QuotientTest T.B.Z.π (T.B.twist D l)) : r.HasSheet :=
  T.sheet_of_tensor_tests C i hi hlen hb
    (fun k hk => T.B.dualTests_of_kernelSpans C hb k (h k hk)) hcan hq

#print axioms Twisted.ordinary_of_kernelSpans
#print axioms Twisted.sheet_of_kernelSpans
end Positive.Active.SelectedFrame.Restriction
end
